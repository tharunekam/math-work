import {pathToFileURL} from "node:url";
import {intervalCaps,buildCapacityCNF,verifyCapacityCNF,verifySmallBoards} from "./capacity_cnf.mjs";
import {createHash} from "node:crypto";
import {readFileSync,writeFileSync} from "node:fs";
import assert from "node:assert/strict";

function buildCentralFormula(width,leftMinimum,rightMinimum,capacities) {
  if(capacities[0]!==0 || capacities.length<=width) throw Error("Insufficient capacity table");
  const formula = buildCapacityCNF(width,leftMinimum,rightMinimum);
  verifyCapacityCNF(formula);
  const {tags,rows}=formula;
  const originalCount=rows.length;
  const byTag=new Map(tags.map((tag,i)=>[JSON.stringify(tag),i+1]));
  const seen=new Set(rows.map(r=>r.clause.join(",")));
  const counts={long_half:0,central:0,duplicate:0,tautology:0};
  function cutoff(right,length,k) {
    if (k===0) return true;
    if (k>length) return false;
    const variable=byTag.get(JSON.stringify([right,"threshold",length,k]));
    if (!variable) throw Error("Unallocated cutoff "+[right,length,k]);
    return variable;
  }
  function negate(literal) { return typeof literal==="boolean" ? !literal : -literal; }
  function append(origin,literals) {
    if(literals.includes(true)) { counts.tautology++; return; }
    const clause=literals.filter(value=>value!==false);
    const key=clause.join(",");
    if(seen.has(key)) { counts.duplicate++; return; }
    seen.add(key);
    rows.push({origin,clause}); counts[origin[0]]++;
  }
  for (const right of [false,true]) {
    const minimum=right ? rightMinimum : leftMinimum;
    for (let length=intervalCaps.length;length<=width;length++) {
      const cap=capacities[length];
      for (let start=0;start+length<=width;start++) {
        for (let k=cap+1;k<=Math.min(start+length,minimum);k++) {
          append(["long_half",right,start,length,k],
            [negate(cutoff(right,start+length,k)),cutoff(right,start,k-cap)]);
        }
      }
    }
  }
  for (let start=0;start<width;start++) {
    for (let finish=1;finish<=width;finish++) {
      const length=width-start+finish;
      if (length>=capacities.length) continue;
      for (let k=0;k<=Math.min(finish,rightMinimum);k++) {
        const before=Math.max(0,leftMinimum+k-capacities[length]);
        if (before<=leftMinimum) {
          append(["central",start,finish,k],
            [negate(cutoff(true,finish,k)),cutoff(false,start,before)]);
        }
      }
    }
  }
  const dimacs="p cnf "+tags.length+" "+rows.length+"\n"+
    rows.map(row=>row.clause.join(" ")+" 0\n").join("");
  return {width,leftMinimum,rightMinimum,capacities,tags,rows,originalCount,counts,dimacs};
}

function verifyCentral(formula) {
  const {width,leftMinimum,rightMinimum,capacities,tags,rows,originalCount}=formula;
  const tagMatches=(a,b)=>a.length===b.length && a.every((v,i)=>v===b[i]);
  const indices=new Map(tags.map((atom,index)=>[atom.join("/"),index+1]));
  function literal(side,n,k,positive) {
    if (k===0 || n<k) return positive===(k===0);
    const tag=[side,"threshold",n,k],id=indices.get(tag.join("/"));
    if (!id || !tagMatches(tag,tags[id-1])) throw Error("Incorrect DIMACS atom");
    return positive ? id : -id;
  }
  for (const {origin,clause} of rows.slice(originalCount)) {
    let bare;
    if (origin[0]==="long_half") {
      const [,right,a,n,k]=origin;
      if (!(0<=a && a+n<=width && n>=intervalCaps.length && n<capacities.length &&
          capacities[n]<k && k<=(right?rightMinimum:leftMinimum))) throw Error("Invalid half window");
      bare=[literal(right,a+n,k,false),literal(right,a,k-capacities[n],true)];
    } else {
      const [,a,e,k]=origin;
      if (!(origin[0]==="central" && a>=0 && a<width && e>=1 && e<=width &&
          k>=0 && k<=Math.min(e,rightMinimum))) throw Error("Invalid crossing window");
      const cap=capacities[width-a+e],need=Math.max(0,leftMinimum+k-cap);
      if (!Number.isSafeInteger(cap) || need>leftMinimum) throw Error("Invalid crossing bound");
      bare=[literal(true,e,k,false),literal(false,a,need,true)];
    }
    if (bare.includes(true) || JSON.stringify(bare.filter(v=>v!==false))!==JSON.stringify(clause))
      throw Error("Origin does not reproduce exact clause "+origin);
  }
  let rawChecks=0;
  for(let a=0;a<width;a++) for(let e=1;e<=width;e++) {
    const cap=capacities[width-a+e];
    if(cap===undefined) continue;
    for(let left=0;left<=a;left++) for(let right=0;right<=e;right++) {
      const suffix=Math.max(0,leftMinimum-left);
      if(suffix>width-a || suffix+right>cap) continue;
      for(let k=0;k<=Math.min(right,rightMinimum);k++) {
        if(left<Math.max(0,leftMinimum+k-cap)) throw Error("Invalid physical inference");
        rawChecks++;
      }
    }
  }
  return {origins:rows.length-originalCount,feasible_count_tests:rawChecks};
}

export {buildCentralFormula,verifyCentral};

if (process.argv[1] && import.meta.url===pathToFileURL(process.argv[1]).href) {
  const receipt=JSON.parse(readFileSync(new URL("../../../checker/forward-capacities-45.json",import.meta.url),"utf8"));
  const caps=receipt.capacities;
  assert.equal(caps.length,46);
  assert.deepEqual(caps.slice(0,intervalCaps.length),intervalCaps);
  const formula=buildCentralFormula(45,21,20,caps);
  const check=verifyCentral(formula);
  const sha256=createHash("sha256").update(formula.dimacs).digest("hex");
  const small=verifySmallBoards((w,l,r)=>buildCentralFormula(w,l,r,caps.slice(0,w+1)),verifyCentral);
  const report={variables:formula.tags.length,clauses:formula.rows.length,base_with_short_windows:formula.originalCount,
    counts:formula.counts,independent_replay:check,sha256,bytes:Buffer.byteLength(formula.dimacs),small};
  const expected=JSON.parse(readFileSync(new URL("./crossing-window.json",import.meta.url),"utf8"));
  assert.deepEqual(report,expected);
  if(process.argv[2]) writeFileSync(process.argv[2],formula.dimacs);
  console.log(JSON.stringify(report));
}
