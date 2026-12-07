'use strict';

/* Reconstruct the original graph, its normalized extreme rays and every half. */
const fs = require('fs');
function assert(test, message) {
  if (!test) throw Error(message);
}
function gcd(a,b) {
  while (b) [a,b] = [b,a%b];
  return a;
}
function geometry(index) {
  const core=3*index-1, order=core+8, missing=2*index-1;
  const labels=Array.from({length:order},(_,j)=>j).filter(j=>j!==missing);
  function adjacent(a,b) {
    if (a>b) return adjacent(b,a);
    if (b<core) return b-a>=index && b-a<2*index;
    if (a<core) return b<core+6 && Math.floor(a/index)===(b-core)%3;
    a-=core; b-=core;
    if (b<6) return b-a===1 || b-a===5;
    if (a<6) return b===6+a%2;
    return a!==b;
  }
  function inverse(a,b) {
    if (a>b) return inverse(b,a);
    if (b<core) {
      if (a===0 && b===missing) return -1;
      return Number(a===b || b-a===index || b-a===core-index);
    }
    if (a<core) {
      b-=core;
      if (b>=6) return 0;
      return Number((a!==0 || b%3===0) && (a!==missing || b%3===1));
    }
    a-=core; b-=core;
    if (b<6) return index-1+Number(a===b&&a%3!==2)-Number(a%3===2&&b-a===3);
    if (a<6) return Number(b===6+a%2);
    return a===b?1:-1;
  }
  const D=labels.map(a=>labels.map(b=>inverse(a,b)-inverse(a,missing)*inverse(b,missing)));
  const neighbors=labels.map(a=>labels.flatMap((b,j)=>adjacent(a,b)?[j]:[]));
  const negativePairs=[];
  for (let b=0;b<labels.length;b++) {
    for (let a=0;a<b;a++) if (D[b][a]<0) negativePairs.push([a,b]);
  }
  assert(negativePairs.length===1,'expected one exceptional pair');
  const [a,b]=negativePairs[0];
  const weightedColumns=[[[a,1],[b,1]]];
  for (let j=0;j<labels.length;j++) {
    if (j===a || j===b) continue;
    weightedColumns.push([[j,1]]);
    if (D[a][j]>0) weightedColumns.push([[j,1],[b,D[a][j]]]);
    if (D[b][j]>0) weightedColumns.push([[j,1],[a,D[b][j]]]);
  }
  const corners=weightedColumns.map(ray=>D.map(row=>ray.reduce((s,[j,k])=>s+k*row[j],0)));
  const groups=labels.map(a=>a<core?Math.floor(a/index):3+a-core);
  return {neighbors,corners,groups};
}
function verify(certificate) {
  const {neighbors,corners,groups}=geometry(certificate.index);
  const size=groups.length, count=corners.length;
  assert(certificate.variant.join()==='0,1','wrong deletion');
  assert(JSON.stringify(corners)===JSON.stringify(certificate.source_corners),'wrong extreme points');
  const groupNames=[...new Set(groups)];
  const members=groupNames.map(g=>groups.flatMap((x,j)=>x===g?[j]:[]));
  for (const order of certificate.group_orders) {
    assert(order.slice().sort((a,b)=>a-b).join()===groupNames.join(),'invalid order');
  }
  const selectors=[], degrees=[], scale=[];
  for (let a=0;a<count;a++) {
    const corner=corners[a];
    const total=corner.reduce((x,y)=>x+y,0);
    assert(corner.every(x=>x>=0),'negative capacity');
    assert(neighbors.every(n=>3*n.reduce((s,j)=>s+corner[j],0)>=total),'row mass');
    const doubled=members.map(g=>2*g.reduce((s,k)=>s+corner[k],0));
    const common=doubled.reduce((s,x)=>x?s*BigInt(x)/gcd(s,BigInt(x)):s,1n);
    scale.push(common*BigInt(total));
    const localSelectors=[],localDegrees=[];
    for (const [kind,spec] of certificate.corner_options[a]) {
      const half=new Array(size).fill(0n);
      if (kind==='p') {
        const assigned=new Set();
        for (const [j,v] of spec) {
          assert(Number.isInteger(j)&&j>=0&&j<size&&!assigned.has(j),'invalid vertex');
          assert(Number.isInteger(v)&&v>0,'invalid amount');
          half[j]=common*BigInt(v);
          assigned.add(j);
        }
      } else {
        assert(kind==='g'&&Number.isInteger(spec)&&spec>=0&&spec<certificate.group_orders.length,'invalid group allocation');
        let remaining=total;
        for (const group of certificate.group_orders[spec]) {
          const k=groupNames.indexOf(group),used=Math.min(remaining,doubled[k]);
          remaining-=used;
          if (!used) continue;
          for (const j of members[k]) half[j]=(common/BigInt(doubled[k]))*BigInt(2*corner[j]*used);
        }
        assert(remaining===0,'incomplete group allocation');
      }
      assert(half.reduce((x,y)=>x+y,0n)===scale[a],'incorrect half mass');
      assert(half.every((v,j)=>v>=0n&&v<=2n*common*BigInt(corner[j])),'coordinate exceeds capacity');
      localSelectors.push(half);
      localDegrees.push(neighbors.map(n=>n.reduce((s,j)=>s+half[j],0n)));
    }
    selectors.push(localSelectors);
    degrees.push(localDegrees);
  }
  const numerators=Array.from({length:count},(_,a)=>new Array(a+1).fill(0n));
  let totalWeight=0n;
  for (const [integer,option] of certificate.mixture) {
    assert(Number.isInteger(integer)&&integer>0&&option.length===count,'invalid probability or option list');
    assert(option.every((v,j)=>Number.isInteger(v)&&v>=0&&v<selectors[j].length),'invalid option');
    const weight=BigInt(integer);
    totalWeight+=weight;
    for (let a=0;a<count;a++) {
      const d=degrees[a][option[a]];
      for (let b=0;b<=a;b++) {
        const s=selectors[b][option[b]];
        numerators[a][b]+=weight*d.reduce((v,x,k)=>v+x*s[k],0n);
      }
    }
  }
  assert(totalWeight===1000000n,'probabilities do not sum to one');
  let bestNum=0n,bestDen=1n,attain;
  for (let a=0;a<count;a++) {
    for (let b=0;b<=a;b++) {
      const n=numerators[a][b],d=8n*totalWeight*scale[a]*scale[b];
      if (n*bestDen>bestNum*d) {
        bestNum=n; bestDen=d; attain=[a,b];
      }
    }
  }
  const factor=gcd(bestNum,bestDen);
  const upper=String(bestNum/factor)+'/'+String(bestDen/factor);
  const success=bestNum*20000n<bestDen*399n;
  assert(success,'the proposed upper bound fails');
  return {index:certificate.index,upper,success,capacities:count,checks:count*(count+1)/2,attain};
}
function replay(cases) {
  const required=Array.from({length:12},(_,i)=>i+4);
  assert(cases.map(c=>c.index).sort((a,b)=>a-b).join()===required.join(),'incomplete degree range');
  return cases.map(verify);
}
const {cases}=JSON.parse(fs.readFileSync(process.argv[2],'utf8'));
console.log(JSON.stringify(replay(cases),null,2));
