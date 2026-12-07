import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {root} from '../../../../projective-grids/complete-three-fibers.mjs';
import {balancedOrbits} from '../../../../projective-grids/balanced-pell-orbits.mjs';
import {firstSieve} from '../../../../projective-grids/single-orbit-exponent-sieve.mjs';
import {parameters} from './rectangle-arithmetic.mjs';
import {field,heightKernel,splitSolutions} from './supported-height-utilities.mjs';

const read=name=>JSON.parse(readFileSync(new URL(name,import.meta.url),'utf8'));
const rows=read('degenerate-supported-rectangles.json').smoothRows.rectangles;
const classes=read('degenerate-rectangle-orbits.json').classes;
const cert=read('joint-degenerate-rectangles.json');
const eq=assert.deepEqual;
const square=n=>root(n)**2n===n;

function append(map,key,v) {
  if (!map.has(key)) map.set(key,[]);
  map.get(key).push(v);
}
function rawHeights(i) {
  const {h,k,d1,d2}=parameters(rows[i]);
  return [[Number(h),String(d1)],[Number(k),String(d2)]];
}
function locallyPossible(data,m) {
  let possible=Array.from({length:m},(_,c)=>c);
  for (const [h,d] of data) {
    const reduced=Number(BigInt(d)%BigInt(m)), squares=new Uint8Array(m);
    for (let u=0;u<m;u++) squares[reduced*u%m*u%m]=1;
    possible=possible.filter(c=>squares[(1+(h%m)*c)%m]);
  }
  return possible.length>0;
}

export function samePair() {
  const groups=new Map(),entries=new Map(cert.systems.map(t=>[t.left+','+t.right,t]));
  const stats={splitRectangles:0,pairs:0,local:0,split:0,sieved:0,duplicates:0,orbits:0,tests:0,maxStage:0};
  for (const [i,row] of rows.entries()) {
    if (classes[i].length) append(groups,row.slice(0,2).join(','),i);
    else if (parameters(row).D===1n) {
      eq(splitSolutions(rawHeights(i),[0,1]).solutions,[]);
      stats.splitRectangles++;
    }
  }
  for (const group of groups.values()) {
    for (let q=0;q<group.length;q++) for (let p=0;p<q;p++) {
      const left=group[p],right=group[q], entry=entries.get(left+','+right);
      assert(entry);
      const data=[...new Map([...rawHeights(left),...rawHeights(right)])].sort((u,v)=>u[0]-v[0]);
      assert(data.length===3 || data.length===4);
      stats.pairs++;
      if (entry.modulus) {
        eq(locallyPossible(data,entry.modulus),false);
        stats.local++;
        continue;
      }
      const proof=entry.proof, s=data.map(([h,d])=>field(heightKernel(h),BigInt(d)));
      let solutions;
      if (proof.method==='split') {
        const [u,v]=proof.pair;
        eq(s[u],s[v]);
        const r=splitSolutions(data,proof.pair);
        eq(r.solutions,proof.solutions);eq(r.divisors,proof.divisors);
        solutions=r.solutions;stats.split++;
      } else {
        eq(proof.method,'sieve');
        const order=proof.order, d=[[0,1],[0,2],[1,2]].map(([u,v])=>String(field(s[order[u]],s[order[v]])));
        eq([...order].sort((u,v)=>u-v),data.map((_,j)=>j));eq(d,proof.D);
        eq(new Set(order.slice(0,3).map(j=>String(s[j]))).size,3);
        const row={X:order.map(j=>data[j][0]),ds:order.map(j=>data[j][1]),per:[0,1,1],D:d};
        const r=firstSieve(row,proof.prime,proof.stage,100000,balancedOrbits,false);
        eq(r,proof.result);eq(r.status,'closed');
        solutions=r.solutions;stats.sieved++;stats.orbits+=r.orbits;
        stats.tests+=r.work;stats.maxStage=Math.max(stats.maxStage,r.at);
      }
      for (const c of solutions) {
        eq(c,rows[left][1]);
        for (const [h,d] of data) {
          const n=1n+BigInt(h)*BigInt(c);assert(n%BigInt(d)===0n && square(n/BigInt(d)));
        }
        stats.duplicates++;
      }
    }
  }
  eq(entries.size,stats.pairs);
  return stats;
}

export function differentPairs(eligibleOnly) {
  const incident=new Map(),byPair=new Map(),triples=new Set();
  for (const [i,row] of rows.entries()) {
    if (eligibleOnly && !classes[i].length) continue;
    const [a,b,h,k,U,V,P,Q]=row.map(BigInt);
    append(byPair,a+','+b,{h,k,left:U*V,right:P*Q});
    for (const [x,y] of [[a,b],[b,a]]) {
      if (!incident.has(x)) incident.set(x,new Set());
      incident.get(x).add(y);
    }
  }
  for (const [x,neighbors] of incident) {
    const list=[...neighbors];
    for (let j=0;j<list.length;j++) for (let i=0;i<j;i++) {
      triples.add([x,list[i],list[j]].sort((u,v)=>u<v?-1:1).join(','));
    }
  }
  let tests=0,multiple=0;
  for (const key of triples) {
    const [a,b,c]=key.split(',').map(BigInt);
    let successfulPairs=0;
    for (const [x,y,z] of [[a,b,c],[a,c,b],[b,c,a]]) {
      let has=false;
      for (const {h,k,left,right} of byPair.get(x+','+y)||[]) {
        tests++;
        if (square(left*(1n+z*h)) && square(right*(1n+z*k))) has=true;
      }
      if (has) successfulPairs++;
    }
    if (successfulPairs>1) multiple++;
  }
  return {triples:triples.size,tests,multiple};
}

const result={same:samePair(),eligible:differentPairs(true),all:differentPairs(false)};
eq(result,cert.totals);
console.log(JSON.stringify(result,null,2));
