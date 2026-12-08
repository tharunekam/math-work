import { readFileSync } from "node:fs";
import { fileURLToPath, pathToFileURL } from "node:url";

/** Make the exact checked-out fork commit the subject of the ordinary upstream stock job. */
export function cleanForkWorkflow(template, { base, head, blob, sha256, variant = "optimized" }) {
  for (const value of [base, head, blob]) {
    if (!/^[0-9a-f]{40}$/.test(value)) throw new Error("Expected full Git object ID");
  }
  if (!/^[0-9a-f]{64}$/.test(sha256) || base === head) throw new Error("Invalid source binding");
  if (variant !== "optimized" && variant !== "original") throw new Error("Unknown certificate variant");
  function replaceOnce(source, before, after) {
    if (source.split(before).length !== 2) throw new Error("Stock workflow template drift at: " + before);
    return source.replace(before, () => after);
  }
  const oldBase = "3631d249884d7a850448a8bce812991e15ab9f21";
  const target = "proofs/oeis-a075788.R1.H3.R1.H2.lean";
  const runner = ".github/workflows/w9061600-mordell82-clean-fork.yml";
  let body = replaceOnce(template, "Verify the exact Mordell proof with the upstream checker on ARM64", "Stock-check the exact one-file Mordell submission fork");
  body = replaceOnce(body, "paths: ['.github/workflows/w9061600-mordell82-arm.yml', 'research/math-fleet/workers/w9061600/submission/*.lean']", "paths: ['" + runner + "']");
  body = replaceOnce(body, "repository: lefttosolve2/open-math-agents\n          ref: " + oldBase, "repository: tharunekam/open-math-agents\n          ref: " + head + "\n          fetch-depth: 2");
  body = replaceOnce(body, "            /data/", "            /" + target + "\n            /data/");
  if (variant === "original") {
    const dir = "research/math-fleet/workers/w9061600";
    const name = target.slice("proofs/".length);
    const path = dir + "/verification/alternate-stock/" + name;
    body = replaceOnce(body,
      '          node "work/' + dir + '/verification/assemble.mjs" >recreated.lean',
      '          git -C work show "HEAD:' + path + '" >recreated.lean');
    body = replaceOnce(body,
      '          cmp recreated.lean "work/' + dir + '/submission/' + name + '"',
      '          cmp recreated.lean "work/' + path + '"');
  }
  body = replaceOnce(body, "          cp recreated.lean \"canonical/$TARGET\"", [
    "          cmp recreated.lean \"canonical/$TARGET\"",
    "          test \"$(git -C canonical rev-parse HEAD^)\" = \"" + base + "\"",
    "          test \"$(git -C canonical rev-list --parents -n 1 HEAD)\" = \"" + head + " " + base + "\"",
    "          test \"$(git -C canonical diff-tree --no-commit-id --name-status -r HEAD)\" = \"$(printf 'A\\t%s' \"$TARGET\")\"",
    "          test \"$(git -C canonical rev-parse HEAD:\"$TARGET\")\" = \"" + blob + "\"",
    "          echo \"" + sha256 + "  canonical/$TARGET\" | sha256sum -c -",
    "          test -z \"$(git -C canonical status --porcelain --untracked-files=no)\"",
    "          git -C canonical rev-parse HEAD >receipt/fork-commit",
    "          git -C canonical diff-tree --no-commit-id --name-status -r HEAD >receipt/one-file-diff.tsv",
  ].join("\n"));
  body = replaceOnce(body, "test \"$(git -C canonical rev-parse HEAD)\" = \"" + oldBase + "\"", "test \"$(git -C canonical rev-parse HEAD)\" = \"" + head + "\"");
  body = replaceOnce(body, "git -C canonical rev-parse HEAD >receipt/canonical-base", "git -C canonical rev-parse HEAD^ >receipt/canonical-base");
  return replaceOnce(body, "name: mordell82-exact-stock-arm64-", "name: mordell82-clean-fork-stock-");
}

if (process.argv[1] && pathToFileURL(process.argv[1]).href === import.meta.url) {
  const [base, head, blob, sha256, variant] = process.argv.slice(2);
  const templatePath = fileURLToPath(new URL("../../../../../.github/workflows/w9061600-mordell82-arm.yml", import.meta.url));
  const template = readFileSync(templatePath, "utf8");
  process.stdout.write(cleanForkWorkflow(template, { base, head, blob, sha256, variant }));
}
