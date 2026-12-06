import {readFileSync} from "node:fs";
import {fileURLToPath} from "node:url";
import {join, dirname} from "node:path";
import {weightedTree} from "../finite-next/generate-priced.mjs";

const [label,seven]=process.argv.slice(2);
if(!/^([0-2])([0-4])$/.test(label)||!/^[0-6]$/.test(seven))throw Error("expected a phase and a residue modulo seven");
const directory=dirname(fileURLToPath(import.meta.url));
const witness=JSON.parse(readFileSync(join(directory,"witness139.json")));
const primes=witness.primes, width=witness.length+1;
if(witness.cutoff!==139||width!==414||primes.slice(0,4).join()!=="2,3,5,7")throw Error("unexpected cutoff");
const profile=[0,Number(label[0]),Number(label[1]),Number(seven)];
const sites=Array.from({length:width},(_,i)=>i+1).filter(n=>profile.every((r,i)=>n%primes[i]!==r));
const tree=weightedTree(sites,primes.slice(4));
process.stdout.write(JSON.stringify({cutoff:139,length:width,profile,tree})+"\n");
