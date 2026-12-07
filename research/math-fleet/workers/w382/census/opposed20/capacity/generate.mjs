import {mkdirSync,writeFileSync} from "node:fs";
import {join} from "node:path";
import {createHash} from "node:crypto";
import {buildCapacityCNF,verifyCapacityCNF,verifySmallBoards} from "./capacity_cnf.mjs";

const output = process.argv[2];
if (!output) throw new Error("Supply the output directory");
const formula = buildCapacityCNF(45,21,20);
const annotations = verifyCapacityCNF(formula);
const smallBoards = verifySmallBoards();
const sha256 = content => createHash("sha256").update(content).digest("hex");
const receipt = {
  statistics:formula.statistics,
  cnf_sha256:sha256(formula.dimacs),
  annotated_rows_sha256:sha256(JSON.stringify(formula.rows)),
  tags_sha256:sha256(JSON.stringify(formula.tags)),
  annotations,small_boards:smallBoards,
  formal_clause_bridge_status:"PENDING_KERNEL_REPLAY",
  unsatisfiability_status:"UNPROVED"
};
mkdirSync(output,{recursive:true});
writeFileSync(join(output,"formula.cnf"),formula.dimacs);
writeFileSync(join(output,"origins.json"),JSON.stringify(formula.rows)+"\n");
writeFileSync(join(output,"tags.json"),JSON.stringify(formula.tags)+"\n");
writeFileSync(join(output,"receipt.json"),JSON.stringify(receipt,null,2)+"\n");
process.stdout.write(JSON.stringify(receipt,null,2)+"\n");
