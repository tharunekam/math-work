import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";
import { spawnSync } from "node:child_process";

const source = readFileSync(new URL("../../../portable-h1/reproduce.mjs", import.meta.url), "utf8");
const digest = createHash("sha256").update(source).digest("hex");
if (digest !== "f45d5cea912416686527ac14a1508a9c546c61079e1aa57f42f3f55a1b7dcd03") {
  throw Error("The canonical H1 numerical classifier has changed: " + digest);
}
const cut = source.indexOf("const expected=[3563,275020,");
if (cut < 0) throw Error("The canonical classifier entry point is missing");
const test = "const verifiedShort = capacities12();\nconst classify = certificateFree(twelveUpper(verifiedShort), 3);\nconst tails13 = tailPool(13);\nconst exception = 2999143;\nconst ordinary = incremental(tails13.filter(w => w !== exception).map(w => w*2**22), 12, classify);\nconst failed = incremental([exception*2**22], 12, classify);\nconst four = incremental([1,3,4,5].map(i => exception*2**22 + 2**i), 12, classify);\nconst smallDigest = createHash(\"sha256\").update(verifiedShort).digest(\"hex\");\nif (smallDigest !== \"b3c0ddf1cc8a35fbc32ecef13a9f91d365fde3b0910be4dcb3f533c864da9ce1\" ||\n    ordinary.words !== 1185 || ordinary.fails !== 0 || failed.fails !== 1 || failed.nodes !== 9222 ||\n    ordinary.nodes + failed.nodes !== 4165389 || four.fails !== 0 || four.nodes !== 20272)\n  throw Error(\"The original JavaScript classifier disagrees with the independent replay: \"+JSON.stringify({smallDigest,ordinary,failed,four}));\nconsole.log(JSON.stringify({smallDigest,ordinary,failed,four}));\n";
const result = spawnSync(process.execPath, ["--input-type=module"], {
  input: source.slice(0, cut) + test, encoding: "utf8", stdio: ["pipe", "inherit", "inherit"]
});
if (result.error) throw result.error;
if (result.status !== 0) process.exit(result.status ?? 1);
