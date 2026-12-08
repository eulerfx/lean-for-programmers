import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";
import { resolveStaffRoles } from "./resolver.ts";

const roles = ["support", "accountManager", "dispatcher", "compliance", "superAdmin"];
const scopes = [{ kind: "all" }, { kind: "clients", tenants: [] },
  { kind: "clients", tenants: [1, 2] }, { kind: "group", id: 7 }];
const alice = [{ role: "dispatcher", scope: scopes[2] }, { role: "compliance", scope: scopes[3] }];
const cases = [];
function add(tenant, assignments, groups) {
  cases.push({ tenant, inputs: { assignments, groups } });
}
add(1, [], []);
add(1, alice, []);
add(1, alice, [7]);
// The first compliance assignment misses; its later match follows dispatcher.
add(1, [alice[1], alice[0], { role: "compliance", scope: scopes[0] }, alice[0]], []);
add(1, [...alice, ...alice], [7, 7]);

// Enumerate ordered pairs, including repeated roles with different scopes.
for (const tenant of [1, 3]) {
  for (const groups of [[], [7]]) {
    for (const role of roles) {
      for (const scope of scopes) {
        for (const other of scopes) {
          add(tenant, [{ role, scope }, { role, scope: other },
            { role: "support", scope: other }], groups);
        }
      }
    }
  }
}

// Render these closed fixtures as Lean literals and execute the repository's resolver.
const ids = values => "[" + values.map(n => "⟨" + n + "⟩").join(", ") + "]";
function leanScope(scope) {
  switch (scope.kind) {
    case "all": return ".all";
    case "clients": return ".clients " + ids(scope.tenants);
    case "group": return ".group ⟨" + scope.id + "⟩";
  }
}
function oracleCall({ tenant, inputs }) {
  const assignments = inputs.assignments.map(a => "⟨." + a.role + ", " + leanScope(a.scope) + "⟩");
  return "  emit ⟨" + tenant + "⟩ ⟨[" + assignments.join(", ") + "], " + ids(inputs.groups) + "⟩";
}
const oracle = [
  "import LeanForProgrammers.IAM.RoleResolver", "open IAM",
  "def roleName : StaffRole → String",
  ...roles.map(role => "  | ." + role + ' => "' + role + '"'),
  "def emit (t : TenantId) (inputs : StaffRoleInputs) : IO Unit :=",
  '  IO.println ("roles:" ++ String.intercalate "," ((resolveStaffRoles t inputs).map roleName))',
  ...cases.flatMap(c => ["#eval do", oracleCall(c)])
].join("\n");
const dir = mkdtempSync(join(tmpdir(), "iam-oracle-"));
try {
  const file = join(dir, "Oracle.lean");
  writeFileSync(file, oracle);
  const output = execFileSync("lake", ["env", "lean", file], {
    cwd: fileURLToPath(new URL("../../../", import.meta.url)), encoding: "utf8"
  });
  const lines = output.split(/\r?\n/).filter(line => line.startsWith("roles:"));
  assert.equal(lines.length, cases.length);
  cases.forEach(({ tenant, inputs }, index) => {
    const expected = lines[index].slice(6).split(",").filter(Boolean);
    const actual = resolveStaffRoles(tenant, inputs);
    const context = JSON.stringify({ tenant, inputs });
    assert.deepEqual(actual, expected, context);
    assert.equal(actual.length, new Set(actual).size, context);
  });
  console.log(cases.length + " differential cases passed");
} finally {
  rmSync(dir, { recursive: true, force: true });
}
