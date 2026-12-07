'use strict';
const fs=require('node:fs'),path=require('node:path');
const {fixedProfile}=require('./compact-terminal-profile.cjs');
const {enumerateCandidates}=require('./verify-terminal-through-32.cjs');
const {embeddedMinimum}=require('./verify-mixed-terminal-64.cjs');
const ca=a=>a.find(x=>x)!==undefined&&a.find(x=>x)<0?a.map(t=>-t):a;
const mul=([a,b,c,d],[e,f,g,h])=>ca([a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h]);
const M=[[1,0,0,1],[0,-1,1,0],[1,1,0,1],[1,-1,0,1]];
const neigh=A=>new Map(A.flatMap(v=>M.map(t=>{let y=mul(v,t);return[y.join(),y]})));

function eightAssignments(shape) {
  const universe=[...neigh(shape).values()];
  if(universe.length!==16)throw Error('unexpected eight-point shape');
  const spheres=[[[1,0,0,1]]],seen=new Set(['1,0,0,1']);
  for(let r=1;r<=3;r++){
    const next=[];
    for(const x of spheres[r-1])for(const t of M.slice(1)){
      const y=mul(x,t),key=y.join();
      if(!seen.has(key)){seen.add(key);next.push(y);}
    }
    spheres.push(next);
  }
  const two=spheres.slice(0,3).flat();
  const tally={subsets:0,markings:0,afterCost:0,afterDistance:0,exposed:0};
  function choose(start,positions){
    if(positions.length<9){
      for(let i=start;i<=universe.length-(9-positions.length);i++)choose(i+1,[...positions,universe[i]]);
      return;
    }
    tally.subsets++;
    const all=neigh(positions);
    // Removing one split point deletes at most its four closed neighbors.
    if(2*all.size-4>33)return;
    for(let j=0;j<9;j++){
      const u=positions[j],paired=positions.filter((_,i)=>i!==j),both=neigh(paired);
      const rot=mul(u,M[1]).join();
      if(paired.some(x=>x.join()===rot))continue;
      for(const delta of [1,2])for(const e of [-1,1]){
        tally.markings++;
        const ray=i=>mul(u,[1,e*i,0,1]).join();
        const score=all.size+both.size+Number(!both.has(rot))+Number(!both.has(ray(delta-1)));
        if(score>33)continue;
        tally.afterCost++;
        // A paired terminal in the projected group has distance D. Its right
        // star cannot reach a positive translation at distance at most D-2.
        if([0,1,2,3,4,5].some(i=>delta+i>=2 && both.has(ray(-i))))continue;
        let compatible=true;
        for(let i=0;i<=3;i++){
          const forbidden=spheres.slice(0,Math.min(4,delta+i)).flat();
          if(paired.some(x=>forbidden.some(w=>mul(x,w).join()===ray(-i)))){
            compatible=false;break;
          }
        }
        if(!compatible)continue;
        tally.afterDistance++;
        const shadow=new Set(paired.flatMap(x=>two.map(w=>mul(x,w).join())));
        if(paired.every(x=>spheres[3].some(w=>!shadow.has(mul(x,w).join()))))tally.exposed++;
      }
    }
  }
  choose(0,[]);
  return tally;
}

function shortDoubleCusps(){
  // The inverse has bottom-right entry a. Thus a,c,d obey the row bound.
  const height=5000,side=2*height+1;
  function encode(c,d){
    if(Math.max(Math.abs(c),Math.abs(d))>=height)throw Error('row overflow');
    return (c<0||c===0&&d<0)?(-c+height)*side-d+height:(c+height)*side+d+height;
  }
  const decode=x=>[Math.floor(x/side)-height,x%side-height];
  let wave=[encode(0,1)],seen=new Set(wave),max=1;
  for(let r=1;r<=25;r++){
    const next=[];
    for(const x of wave){const [c,d]=decode(x);
      for(const y of [encode(d,-c),encode(c,c+d),encode(c,d-c)])
        if(!seen.has(y)){seen.add(y);next.push(y);}
    }
    wave=next;
  }
  for(const x of seen){let [c,d]=decode(x);max=Math.max(max,c,Math.abs(d));}
  if(max!==1549||seen.size!==242786)throw Error('radius-25 row count');
  const exceptions=new Map();let candidates=0;
  for(const x of seen){
    const [c,d]=decode(x);if(c<1024)continue;
    for(const n of [c-1,c+1]){
      if(n<1025)continue;
      const residue=(d%n+n)%n,k=Math.min(residue,n-residue);
      if(k<25||200*k>93*n)continue;
      for(const a0 of [d,-d])for(let t=Math.ceil((-max-a0)/n);a0+n*t<=max;t++){
        const a=a0+n*t;if((a*d-1)%c)continue;
        // The determinant fixes b; imposing a separate bound on b is unnecessary.
        candidates++;
        exceptions.set(n,Math.min(k,exceptions.get(n)??Infinity));
      }
    }
  }
  return {rows:seen.size,max,candidates,exceptional:[...exceptions].sort((a,b)=>a[0]-b[0])};
}

function partitions(table){
  const summaries=[];
  for(const s of [2,4]){
    const p=(66-s)/2;
    let total=0,deficient=0;const unpaid=[];
    for(let j=0;2*j<=p;j++){
      function visit(rem,max,parts,base){
        if(rem){for(let q=1;q<=Math.min(rem,max);q++)visit(rem-q,q,[...parts,q],base+table[q][0]);return;}
        total++;if(base>=132)return;
        deficient++;
        const left=new Set(parts).size===parts.length?2*s:0;
        if(base+left<132)unpaid.push([j,parts,base,left]);
      }
      visit(p-2*j,p,[],2*table[j][s/2]);
    }
    summaries.push({s,total,deficient,unpaid});
  }
  return summaries;
}

function finiteRows(dir){
  // Older regional CSVs can live in a subdirectory of enumeration.
  const rows=new Map();
  function visit(d){
    for(const f of fs.readdirSync(d,{withFileTypes:true})){
      const name=path.join(d,f.name);
      if(f.isDirectory()){visit(name);continue;}
      if(!/^signed-sphere-polynomials-(2-1024|1025-1105|1106-1200)\.csv$/.test(f.name))continue;
      for(const line of fs.readFileSync(name,'utf8').trim().split('\n').slice(1)){
        const cells=line.split(',').map(Number);rows.set(cells[0],cells.slice(1));
      }
    }
  }
  visit(dir);return rows;
}
function verify(){
  const table=fixedProfile(3,32,4).profile;
  const geometry=k=>enumerateCandidates(k,false,{slack:1,shapesOnly:true}).owned;
  const eight=geometry(8),six=geometry(6);if(eight.length!==2||six.length!==1)throw Error('exposed shapes');
  const transfers=eight.map(eightAssignments);
  if(transfers.some(x=>x.subsets!==11440||x.afterCost!==24||x.afterDistance!==8||x.exposed))throw Error('eight-point transfer');
  const hex=embeddedMinimum(10,1,six[0]);
  if(hex.minimum!==42||hex.assignments!==132)throw Error('six-point transfer');
  const cusp=shortDoubleCusps(),rows=finiteRows(path.resolve(__dirname,'../../enumeration'));
  if(rows.size!==1199||![...Array(1199)].every((_,i)=>rows.has(i+2)))throw Error('finite level coverage');
  const finite=[...rows].filter(([n,v])=>n>=4&&v.at(-1)<=66);
  if(finite.some(([n,v])=>v.at(-1)>v.at(-2)))throw Error('finite terminal nonrise');
  const exceptional=cusp.exceptional.map(([n,k])=>[n,k,rows.get(n).length-1]);
  if(exceptional.some(([,k,D])=>k<=D)||cusp.candidates!==20)throw Error('short double cusp');
  return {partitions:partitions(table),cusp,exceptional,hex,transfers,finiteLevels:finite.length};
}
if(require.main===module)console.log(JSON.stringify(verify()));
module.exports={eightAssignments,shortDoubleCusps,partitions,verify};
