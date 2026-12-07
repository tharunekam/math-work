import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {spawnSync} from 'node:child_process';
import {fileURLToPath} from 'node:url';
import {rectangles,idempotentRectangles,parameters,bounded,decision,progressions,readProgressions}
  from './rectangle-arithmetic.mjs';
import {recover} from './rectangle-points.mjs';
import {genericCover} from '../../../../sadowski-special-fibers/verify_generic_norm_cover.mjs';

const read=name=>readFileSync(new URL(name,import.meta.url),'utf8');
const master=JSON.parse(read('degenerate-supported-rectangles.json'));
const proofs=JSON.parse(read('degenerate-rectangle-orbits.json'));
const points=JSON.parse(read('degenerate-rectangle-points.json'));
const rows=master.smoothRows.rectangles, limit=10n**100n;
const pointRecord=r=>[r.hits,r.visits,r.passes,r.marks.map(v=>v[0])];
const serial=row=>row.join(',');
const equal=assert.deepEqual;

function checkRows(start,end) {
  let pos=master.bounded.slice(0,start).reduce((n,r)=>n+r.coeff.length,0);
  const stat={firstLines:0,firstSteps:0,secondLines:0,secondSteps:0,orbits:0,conditions:0,states:0,
    coefficients:0,sieveHits:0,groupVisits:0};
  for (let i=start;i<end;i++) {
    const row=rows[i], [a,b,h,k]=row;
    const first=bounded(row,limit), second=bounded(row,limit,true);
    equal(first,master.bounded[i]);
    equal(second.coeff,first.coeff);
    stat.firstLines+=first.lines; stat.firstSteps+=first.steps;
    stat.secondLines+=second.lines; stat.secondSteps+=second.steps;
    const review=decision(row,proofs.decisions[i]);
    for (const key of ['orbits','conditions','states']) stat[key]+=review[key];
    if (first.D==='1') {
      const {r,k,d1,h}=parameters(row);
      assert(r*r<k*k*d1*(1n+h*limit) && (r*r+1n)**2n<=4n*k*k*d1*(1n+h*limit));
      equal(second.coeff,[]);
    }
    const classes=progressions(row);
    equal(classes,proofs.classes[i]);
    const boundedByUnits=readProgressions(row,classes,limit);
    equal(boundedByUnits.coeff,first.coeff);
    equal(boundedByUnits.least,proofs.least[i]);
    equal(classes.length>0,['single','infinite'].includes(proofs.decisions[i][0]));
    for (const c of first.coeff) {
      const result=recover([a,b,c],[h,k],points.limit);
      equal(pointRecord(result),points.inputs[pos++]);
      stat.coefficients++; stat.sieveHits+=result.hits; stat.groupVisits+=result.visits;
    }
  }
  return stat;
}

function total() {
  const raw=read('author-rows-small-summand.txt');
  const byIdempotents=idempotentRectangles(raw), byUnitary=rectangles(raw);
  equal(byIdempotents.rows,rows);
  equal(byUnitary.rows.map(serial).sort(),rows.map(serial).sort());
  equal([byIdempotents.consecutive,byIdempotents.idempotents,rows.length],[1500,21628,4516]);
  equal(new Set(rows.map(row=>serial(row.slice(0,2)))).size,3291);
  equal(proofs.classes.filter(a=>a.length).length,1435);
  equal(proofs.classes.reduce((n,a)=>n+a.length,0),1611);
  equal(proofs.least.filter((a,i)=>a && master.bounded[i].coeff.length===0).length,496);
  const sum={};
  for (let start=0;start<rows.length;start+=100) {
    const args=['--max-old-space-size=384',fileURLToPath(import.meta.url),'--rows',String(start),
      String(Math.min(start+100,rows.length))];
    const child=spawnSync(process.execPath,args,{encoding:'utf8'});
    if (child.status!==0) throw Error(child.stderr||'row process failed');
    for (const [key,value] of Object.entries(JSON.parse(child.stdout))) sum[key]=(sum[key]||0)+value;
  }
  equal(sum,{firstLines:11809,firstSteps:2142964,secondLines:33201,secondSteps:3140401,
    orbits:17855,conditions:18159,states:98701,coefficients:4440,sieveHits:9531,groupVisits:190584});
  equal(points.inputs.length,4440);
  const allModels=new Set(), richModels=new Set(), smallIndices=[];
  let j=0;
  const regularRectangles=new Set();
  for (const [i,row] of rows.entries()) for (const c of master.bounded[i].coeff) {
    const model=[row[0],row[1],c].join(',');
    allModels.add(model);
    if (BigInt(c)<=10000n) smallIndices.push(j);
    const [a,b,h,k]=row.map(BigInt), delta=BigInt(c)-a-b;
    if (delta>0n && delta%(a*b)===0n && delta/(a*b)!==h && delta/(a*b)!==k) regularRectangles.add(i);
    if (points.inputs[j++][3].length>=4) richModels.add(model);
  }
  equal(allModels.size,4440);
  equal(regularRectangles.size,343);
  equal([...richModels].sort(),points.rich.map(s=>s.abc.join(',')).sort());
  for (const proof of points.rich) equal(genericCover(proof.abc),proof);
  equal(points.smallCurves.map(v=>v[0]).sort((a,b)=>a-b),smallIndices);
  const smallHistogram={};
  for (const [i,proof] of points.smallCurves) {
    equal(allModels.has(proof.abc.join(',')),true);
    equal(genericCover(proof.abc),proof);
    equal(proof.marks.map(v=>v[0]),points.inputs[i][3]);
    smallHistogram[proof.marks.length]=(smallHistogram[proof.marks.length]||0)+1;
  }
  equal(smallHistogram,{2:28,3:9,4:2,5:1});
  let farHits=0,farVisits=0;
  for (const [i,c,n,...expected] of points.far) {
    const [a,b,h,k]=rows[i];
    const delta=BigInt(c)-BigInt(a)-BigInt(b), divisor=BigInt(a)*BigInt(b);
    if (delta>0n && delta%divisor===0n && ![h,k].includes(String(delta/divisor))) regularRectangles.add(i);
    assert(BigInt(c)>limit && c.length<=500 && BigInt(n)>=0n);
    const result=recover([a,b,c],[h,k],points.limit);
    equal(pointRecord(result),expected);
    farHits+=result.hits;farVisits+=result.visits;
  }
  equal([points.far.length,farHits,farVisits],[288,610,12160]);
  equal(regularRectangles.size,407);
  return {rows:rows.length,admissible:1435,progressions:1611,...sum,farRows:points.far.length,
    fullFibers:points.rich.map(p=>({abc:p.abc,marks:p.marks}))};
}

if (process.argv[2]==='--rows') console.log(JSON.stringify(checkRows(Number(process.argv[3]),Number(process.argv[4]))));
else console.log(JSON.stringify(total(),null,2));
