"use strict";
const assert=require("node:assert/strict"),{inventory}=require("./inventory"),{tally}=require("./tally"),{check}=require("./matrix"),base="./prior/prior/prior/prior";
const atoms=require("./energy-six-receipt.json").residual.map(x=>{const w=Array.from({length:31},(_,i)=>i+1);x.inner.forEach((v,d)=>{if(d)w[v-1]=d;});return w;});
const manifest=require("./packets.json"),r=tally(inventory(),manifest.map(row=>check(row,false)),require(base+"/core/low-counter").lowCounter,require(base+"/core/energy-histogram").countEnergies,require("./prior/receipt.json"),atoms);
assert.equal(r.n,32);console.log(JSON.stringify(r));