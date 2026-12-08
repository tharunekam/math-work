import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";
import { capacity, trimChooseCache } from "./capacity.mjs";
import { factorTables, candidate, checkCandidate, mixedCandidate, checkMixed }
  from "../../paired/large-target-sieve/affine-strip/twenty-five.mjs";

// r entries of the 29 relevant (k,r,a,b) rows in the intermediate-order proof.
const middle = new Map([[85,60],[89,63],[91,64],[95,67],[97,68],[101,71],[103,72],[107,74],[109,76],[113,78],[115,80],[119,82],[121,83],[125,86],[127,87],[131,90],[133,91],[137,94],[139,95],[143,97],[145,99],[149,101],[151,103],[155,105],[157,106],[161,109],[163,110],[167,113],[169,114]]);
const tri = n => n*(n-1)/2;

function profiles(m) {
  const root = Math.floor((1+Math.sqrt(8*m+1))/2);
  const result = [];
  for (let h=1; h<=5; h++) {
    let missingColorSafe = true;
    for (let shift=2; shift<h; shift++) {
      const value = m-shift;
      const n = Math.floor((1+Math.sqrt(8*value+1))/2);
      if (tri(n)===value) missingColorSafe = false;
    }
    if (!missingColorSafe) continue;
    const x = m-h;
    for (let s=root-1; s<=root+3; s++) {
      if (!(tri(s-2)<x && x<tri(s))) continue;
      if (tri(s-1)>=x && (tri(s-1)-x)%2===0) continue;
      const r = Math.floor((tri(s)-x+1)/2);
      if (tri(s)-2*(r-1)<=x) throw new Error("Invalid dense threshold");
      result.push([h,s,r]);
    }
  }
  return result;
}

function exceptionTotals(m, k) {
  const low = 25*m+1;
  const high = 512*m-1;
  const deficit = tri(k)-m;
  const pathSize = Math.floor((k-2)/(deficit+1));
  const pairs = profiles(m);
  const intervals = [[],[]];
  const firstOrder = Math.floor(Math.sqrt(2*low))-3;
  const lastOrder = Math.ceil(Math.sqrt(2*high))+5;
  for (let n=firstOrder; n<=lastOrder; n++) {
    for (const [h,s,r] of pairs) {
      const top = tri(n)+h;
      const bottom = top-2*capacity(Math.floor(n/4),s,r);
      intervals[top%2].push([bottom,top]);
    }
    if (pathSize>=1) {
      const bottom = tri(n)+1;
      const top = bottom+n-Math.ceil(n/pathSize);
      for (let parity=0; parity<2; parity++) {
        intervals[parity].push([bottom+(parity-bottom%2+2)%2,
          top-(top%2-parity+2)%2]);
      }
    }
  }

  const totals = [];
  function appendGap(first, end) {
    while ((first-m)%3!==0) first+=2;
    for (let c=first; c<=end; c+=6) totals.push(c);
  }
  for (let parity=0; parity<2; parity++) {
    let cursor = low+(parity-low%2+2)%2;
    for (const [bottom,top] of intervals[parity].sort((a,b)=>a[0]-b[0])) {
      if (top<cursor) continue;
      if (bottom>high) break;
      if (bottom>cursor) appendGap(cursor,Math.min(bottom-1,high));
      cursor = Math.max(cursor,top+2);
    }
    appendGap(cursor,high);
  }
  return totals.sort((a,b)=>a-b);
}

function progressions(m, totals) {
  const lines = [];
  for (let parity=0; parity<2; parity++) {
    let first;
    let last;
    for (const c of totals) {
      if (c%2!==parity) continue;
      if (first===undefined) {
        first = last = c;
      } else if (c===last+6) {
        last = c;
      } else {
        lines.push([m,first,last].join(","));
        first = last = c;
      }
    }
    if (first!==undefined) lines.push([m,first,last].join(","));
  }
  return lines;
}

function solveAffine(batch, counts) {
  const maximum = Math.max(...batch.map(([,totals])=>totals.at(-1)))+20;
  const tables = factorTables(maximum);
  const logs = [0];
  for (let j=1; j<=maximum; j++) logs.push(logs[j-1]+Math.log(j));
  for (const [m,totals] of batch) {
    for (const c of totals) {
      let found = false;
      for (let h=1; h<=4; h++) {
        const witness = candidate(m,c,h,tables);
        if (witness===null) continue;
        checkCandidate(m,c,h,witness,tables);
        counts.constant++;
        found = true;
        break;
      }
      if (found) continue;
      const witness = mixedCandidate(m,c,tables,logs);
      if (witness===null) throw new Error(`Uncovered target ${m} at total ${c}`);
      checkMixed(m,c,witness,tables);
      counts.ordered++;
    }
  }
}

function run() {
  const raw = readFileSync(new URL("../../paired/affine-grid/all-c-targets-2656.json",import.meta.url));
  const gitBlob = createHash("sha1").update(`blob ${raw.length}\0`).update(raw).digest("hex");
  if (gitBlob!=="61a6bde9344404958945f3eac4ae14c9ea51ddf7") throw new Error("Unexpected earlier roster");
  const prior = new Set(JSON.parse(raw));
  const counts = {lower:3531,upper:14302,prior:0,checked:0,finiteTargets:0,constant:0,ordered:0};
  const emitted = ["target,first,last"];
  const jobs = [];
  for (let m=counts.lower; m<=counts.upper; m++) {
    const k = Math.floor((1+Math.sqrt(8*m+1))/2)+1;
    if (!(tri(k-1)<=m && m<tri(k))) throw new Error("Incorrect triangular order");
    const r = middle.get(k);
    if (prior.has(m) || k%2===0 || k%3===0 || tri(k)-m<=12 ||
        m<=tri(k+1)-2*Math.floor(3*k/4)+1 || (r && m<=tri(k+1)-2*(r-1)+1)) {
      counts.prior++;
      continue;
    }
    counts.checked++;
    const totals = exceptionTotals(m,k);
    trimChooseCache();
    if (totals.length) {
      counts.finiteTargets++;
      jobs.push([m,totals]);
      emitted.push(...progressions(m,totals));
    }
  }
  const recorded = readFileSync(new URL("./finite-gaps.csv",import.meta.url),"utf8");
  if (emitted.join("\n")+"\n"!==recorded) throw new Error("Exception progressions differ");
  for (let i=0; i<jobs.length; i+=30) solveAffine(jobs.slice(i,i+30),counts);
  if (counts.prior!==9857 || counts.checked!==915 || counts.finiteTargets!==244 ||
      counts.constant!==253143 || counts.ordered!==1) throw new Error("Coverage counts differ");
  console.log(JSON.stringify(counts));
}

run();
