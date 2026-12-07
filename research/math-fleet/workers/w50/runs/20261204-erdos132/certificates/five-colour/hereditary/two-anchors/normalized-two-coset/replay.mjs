import fs from "node:fs";
import {createHash} from "node:crypto";
import {verify} from "./normalized_sieve.mjs";
import {verify as cyclotomicFallback} from "../two-coset-cutoff/exact_two_cosets.mjs";
const receipt=JSON.parse(fs.readFileSync(new URL("./all-orders.json",import.meta.url)));
const digest=createHash("sha256").update(fs.readFileSync(new URL("./normalized_sieve.mjs",import.meta.url))).digest("hex");
if(digest!==receipt.source_sha256) throw Error("generator bytes changed");
let total=0;
for(const record of receipt.arities){
  const m=record.m, first=Math.floor(m/2), labels=m+first;
  const r=verify(m,first,first+1);
  if(r.normalized_assignments!==labels**2||r.primitive_character!==record.primitive_character||r.modular_coprimality_prime!==record.prime||r.identically_center_or_on_circle!==record.identities||r.exact_saturation_and_resultant!==record.first_prime_closed) throw Error("first-character replay differs at order "+m);
  const pending=r.exceptional.map(x=>x.requiresSecond);
  if(JSON.stringify(pending)!==JSON.stringify(record.residual.map(x=>x.anchor))) throw Error("residual anchor list differs at order "+m);
  for(const {anchor,second_prime} of record.residual){
    if(!second_prime){if(m!==6)throw Error("unexpected characteristic-zero fallback");continue;}
    const [i,j,k]=anchor, s=verify(m,i,i+1,j,j+1,k,k+1,second_prime);
    if(s.modular_coprimality_prime!==second_prime||s.exceptional.length) throw Error("second-character replay differs");
  }
  if(m===6){const f=cyclotomicFallback(6,first,first+1);if(f.exceptional.length||f.full_cyclotomic_branches!==2||f.normalized_assignments!==81)throw Error("true sixth-order phase ideals changed");}
  total+=r.normalized_assignments; console.log("order",m,"assignments",r.normalized_assignments,"first-prime survivors",pending.length);
}
if(total!==6451)throw Error("first-cross coverage incomplete");
console.log("ALL 6451 cross-normalized tuples rejected");
