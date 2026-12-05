// Run: node coupled-ternary-towers.mjs coupled-ternary-primitive-parts.json
import {readFileSync} from 'node:fs';

const SCALE = 1n << 72n;
const ceil = (n,d) => (n+d-1n)/d;
const floorLog = n => BigInt(n.toString(2).length-1);

function cost(Q,p) {
  let lo=0n, hi=16n*SCALE;
  while (lo+1n<hi) {
    const z=(lo+hi)/2n;
    if (z**3n*Q**4n >= 864n*SCALE**3n) hi=z;
    else lo=z;
  }
  const characteristic=ceil(48n*SCALE,p);
  const combined=characteristic>hi ? characteristic : hi;
  const linear=ceil(2n*SCALE,Q);
  return linear<combined ? linear : combined;
}

function fibList(Q,p) {
  const f=[0n,1n];
  for (let i=2;i<12*Q;i++) f.push((f[i-1]+f[i-2])%p);
  return f;
}

function compressedCells(Q,p,h,g) {
  const f=fibList(Q,p), labels=new Map, cells=new Uint32Array(Q*Q);
  const ys=Array.from({length:Q},(_,k)=>f[2*g+12*k]**2n%p);
  let n=0;
  for (let i=0;i<Q;i++) {
    const x=f[2*h+12*i];
    for (const y of ys) {
      let z=x+y;
      if (z>=p) z-=p;
      let id=labels.get(z);
      if (id===undefined) { id=labels.size; labels.set(z,id); }
      cells[n++]=id;
    }
  }
  return [cells,new Uint32Array(labels.size)];
}

function jointBound(Q,h,g,primes) {
  const planes=primes.map(p=>compressedCells(Q,BigInt(p),h,g));
  let lower=Q*Q, nodes=0;
  function visit(depth,live) {
    nodes++;
    const peaks=[];
    for (let t=depth;t<planes.length;t++) {
      const [cells,hist]=planes[t]; hist.fill(0);
      let peak=0;
      for (const i of live) {const hit=++hist[cells[i]]; if(hit>peak) peak=hit;}
      peaks.push(peak);
    }
    const cap=peaks.reduce((a,b)=>a+b,0);
    if (live.length-cap>=lower) return;
    if (depth===6) {lower=live.length-cap;return;}
    const [cells,hist]=planes[depth], tail=cap-peaks[0], choices=[];
    for (let id=0;id<hist.length;id++) {
      if (hist[id] && live.length-hist[id]-tail<lower) choices.push([hist[id],id]);
    }
    choices.sort((a,b)=>b[0]-a[0]);
    for (const [count,id] of choices) {
      if (live.length-count-tail>=lower) break;
      visit(depth+1,live.filter(i=>cells[i]!==id));
    }
  }
  visit(0,Uint32Array.from({length:Q*Q},(_,i)=>i));
  return [lower,nodes];
}

function knownPeak(Q,prime,D) {
  const p=Number(prime);
  if (!Number.isSafeInteger(p) || p>2**51) throw Error('nonexact Number range');
  const f=Float64Array.from(fibList(Q,BigInt(prime)),Number);
  const counts=p<80000000 ? new Uint32Array(p) : null, peaks=[];
  for (let h=0;h<(D===6*Q?3:6);h++) for (let g=0;g<=1;g++) {
    if (counts) counts.fill(0);
    const sparse=counts?null:new Map;
    const ys=Array.from({length:Q},(_,k)=>Number(BigInt(f[2*g+12*k])**2n%BigInt(prime)));
    let peak=0;
    for (let i=0;i<Q;i++) {
      const x=f[2*h+12*i];
      for (const y of ys) {
        let z=x+y,hit;
        if (z>=p) z-=p;
        if (counts) hit=++counts[z];
        else {hit=(sparse.get(z)||0)+1;sparse.set(z,hit);}
        if (hit>peak) peak=hit;
      }
    }
    peaks.push([h,g,peak]);
  }
  return {Q,prime,D,peaks,peak:Math.max(...peaks.map(x=>x[2]))};
}

function returns(bits,p) {
  let x=0n,y=1n;
  for (const bit of bits) {
    const a=x*(2n*y-x+p)%p,b=(x*x+y*y)%p;
    if (bit==='0') {x=a;y=b;}
    else {x=b;y=(a+b)%p;}
  }
  return x===0n&&y===1n;
}

function scan(j) {
  const Q=3**j,B=Q*2**20;
  if (!Number.isSafeInteger(B)) throw Error('unsafe bound');
  const small=[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97];
  const rows=[];
  for(const [D,start] of [[6*Q,6*Q+1],[12*Q,12*Q+1],[12*Q,6*Q-1]]) {
    const last=Math.floor((B-start)/D),blocked=new Uint8Array(last+1);
    for (const p of small) {
      const a=D%p;
      if (!a) continue;
      let k=0;
      while ((start%p+a*k)%p!==0) k++;
      for (;k<=last;k+=p) blocked[k]=1;
    }
    const bits=D.toString(2), isSplit=start===D+1, possible=[];
    let screened=0;
    for (let k=0;k<=last;k++) {
      if (blocked[k]) continue;
      const p=start+D*k, r=p%5;
      if (isSplit !== (r===1||r===4)) continue;
      screened++;
      if (returns(bits,BigInt(p))) possible.push(String(p));
    }
    rows.push({D,start,candidates:last+1,screened,possible});
  }
  return {j,Q,B,rows};
}

const hints={
  1458:['67234945243909760461','64642456533364216165903625998192510598323380531684784427098565775883411861'],
  2916:['112449868882584427122497','9609296992394725016206404165562861','342249318383371139020458697145863564912038901'],
  8748:['303701402509217','41618896113209483535601111034221']
};

function certify(table,joint,peaks,scans,useHints) {
  let known=0n,unknown=0n,middle=0n;
  const parts=[],middleTrace=[];
  for (const row of table.items.filter(r=>r.j>=5)) {
    const Q=3n**BigInt(row.j), B=BigInt(row.trial_cutoff+1);
    let quota=row.extra_prime_quota;
    if (useHints && hints[row.true_period]) {
      let rem=BigInt(row.residual); const pieces=[];
      for (const s of hints[row.true_period]) {
        const n=BigInt(s);
        if (rem%n) throw Error('false divisor '+s);
        rem/=n; pieces.push(n);
      }
      if (rem>1n) pieces.push(rem);
      const counts=pieces.map(n=>{let i=0;while(n>=B){n/=B;i++;}return i;});
      quota=Math.min(quota,counts.reduce((a,b)=>a+b,0));
      parts.push({D:row.true_period,pieces:pieces.map(String),counts,quota});
    }
    unknown+=BigInt(quota)*cost(Q,B);
    for (const p of row.explicit_primes) {
      const measurement=peaks.find(x=>x.D===row.true_period&&x.prime===p);
      known+=measurement?ceil(BigInt(measurement.peak)*SCALE,Q*Q):cost(Q,BigInt(p));
    }
  }
  for (const entry of scans) {
    const Q=BigInt(entry.Q),B=BigInt(entry.B);
    const K=(5n+14n*Q)/(5n*floorLog(B));
    let layer=K*cost(Q,B);
    for (const row of entry.rows) for (const p of row.possible) layer+=cost(Q,BigInt(p));
    middle+=layer; middleTrace.push([entry.j,String(K),String(layer)]);
  }
  const low=BigInt(joint.lower)*SCALE/6561n, tail=ceil(SCALE,500n);
  const survive=low-known-unknown-middle-tail;
  if (survive<=0n) throw Error('inconclusive');
  return {base:[joint.lower,6561],known:String(known),unknown:String(unknown),middle:String(middle),tail:String(tail),survive:String(survive),parts,middleTrace};
}

function run(table) {
  const primes=table.items.filter(r=>r.j<=4).flatMap(r=>r.explicit_primes).sort((a,b)=>BigInt(a)<BigInt(b)?-1:1);
  const cells=[];
  for (let h=0;h<6;h++) for(let g=0;g<6;g++) cells.push(jointBound(81,h,g,primes));
  const joint={primes,cells,lower:Math.min(...cells.map(x=>x[0]))}; const peaks=[],scans=[];
  for (const r of table.items.filter(r=>r.j>=5&&r.j<=7)) for (const p of r.explicit_primes) peaks.push(knownPeak(3**r.j,p,r.true_period));
  for (let j=11;j<=20;j++) scans.push(scan(j));
  const strengthened=certify(table,joint,peaks,scans,true), unassisted=certify(table,joint,peaks,scans,false);
  if(strengthened.survive!=='74343347578178382962'||unassisted.survive!=='8165559209952453083')throw Error('result differs');
  return {primitive_input:'0b8ff3c7cd3b29198687cb9d1c0f43dc4ed0b299',scale:String(SCALE),joint,peaks,scans,hints,strengthened,unassisted};
}
const table=JSON.parse(readFileSync(process.argv[2],'utf8'));
console.log(JSON.stringify(run(table),null,2));
