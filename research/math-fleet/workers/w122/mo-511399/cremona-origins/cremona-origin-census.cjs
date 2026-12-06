'use strict';
const {gcd,rational,compatibleSubsets}=require('./common-origin-gcd.cjs');
const {readFileSync}=require('node:fs');
const {join}=require('node:path');
const {createHash}=require('node:crypto');
const assert=require('node:assert/strict');

function parseList(str){return str==='[]'?[]:str.slice(1,-1).split(',').map(BigInt)}
function isqrt(n){if(n<0n)throw Error('Negative square root');if(n<2n)return n;let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){let y=(x+n/x)/2n;if(y>=x)return x;x=y}}
function getRoots(cf,points){const [a1,a2,a3,a4,a6]=cf,b2=a1*a1+4n*a2,b4=a1*a3+2n*a4,b6=a3*a3+4n*a6;
  const cubic=x=>((x+b2)*x+8n*b4)*x+16n*b6;
  for(const x of points){const z=4n*x;if(cubic(z)!==0n)continue;const b=z+b2,c=b*z+8n*b4,D=b*b-4n*c;if(D<=0n)return null;const u=isqrt(D);if(u*u!==D||(u-b)%2n)return null;const roots=[z,(u-b)/2n,(-u-b)/2n].sort((a,b)=>a<b?-1:1);if(roots.some(e=>cubic(e)))throw Error('Invalid two torsion roots');return roots}
  return null;
}
function translatePool(roots,xs){const vals=new Map();function add(n,d=1n){const r=rational(n,d);vals.set(String(r),r)}for(const x of xs){const z=4n*x;add(z);for(let i=0;i<3;i++){const r=roots[i],h=z-r;if(h)add(r*h+(r-roots[(i+1)%3])*(r-roots[(i+2)%3]),h)}}for(const r of roots)add(r);return {roots,values:[...vals.values()]}}
function exhaustiveRoots(cf) {
  const [a1,a2,a3,a4,a6]=cf;
  const b=a1*a1+4n*a2,c=8n*(a1*a3+2n*a4),d=16n*(a3*a3+4n*a6);
  for(const ell of [3,5,7,11,13]) {
    const P=BigInt(ell),B=Number((b%P+P)%P),C=Number((c%P+P)%P),D=Number((d%P+P)%P);
    let roots=0,sum=0;
    for(let x=0;x<ell;x++)if((((x+B)*x+C)*x+D)%ell===0){roots++;sum=x}
    if(!roots || (roots===1 && ((3*sum+B)%ell!==0 || (3*sum*sum+2*B*sum+C)%ell!==0))) return null;
  }
  const delta=b*b-3n*c;
  if(delta<=0n)return null;
  const square=isqrt(delta),ceil=square*square===delta?square:square+1n;
  const top=-b-ceil;
  let high=top>=0n?top/3n:(top-2n)/3n;
  const poly=x=>((x+b)*x+c)*x+d;
  if(poly(high)<0n)return null;
  const abs=x=>x<0n?-x:x;
  let low=-2n-abs(b)-abs(c)-abs(d);
  while(low+1n<high){const mid=low+(high-low)/2n;if(poly(mid)<0n)low=mid;else high=mid}
  if(poly(high)!==0n)return null;
  const B=b+high,C=c+high*B,disc=B*B-4n*C;
  if(disc<=0n)return null;
  const s=isqrt(disc);
  if(s*s!==disc||(s-B)%2n)return null;
  const found=[high,(-B-s)/2n,(-B+s)/2n].sort((x,y)=>x<y?-1:1);
  if(found.some(e=>poly(e)) || found[0]===found[1] || found[1]===found[2])throw Error('Root factorization');
  return found;
}
function expandedPool(roots,xs) {
  const b=-roots.reduce((s,x)=>s+x,0n),c=roots[0]*roots[1]+roots[1]*roots[2]+roots[2]*roots[0];
  const points=xs.map(x=>{const z=4n*x,value=roots.reduce((s,e)=>s*(z-e),1n),y=isqrt(value);if(y*y!==value)throw Error('Non-point');return [z,y]});
  const initial=new Map(),all=new Map();
  function record(n,d=1n){const r=rational(n,d);initial.set(String(r),r)}
  for(const [z] of points)record(z);
  for(let i=0;i<points.length;i++) {
    const [x,y]=points[i];
    if(y){const s=3n*x*x+2n*b*x+c,t=2n*y;record(s*s-(b+2n*x)*t*t,t*t)}
    for(let j=i+1;j<points.length;j++) {
      const [z,w]=points[j],t=z-x,T=t*t;
      for(const s of [w-y,w+y])record(s*s-(b+x+z)*T,T);
    }
  }
  for(const [n,h] of initial.values()){
    all.set(String([n,h]),[n,h]);
    for(let i=0;i<3;i++){const e=roots[i],diff=n-e*h;if(!diff)continue;
      const x=rational(e*diff+h*(e-roots[(i+1)%3])*(e-roots[(i+2)%3]),diff);
      all.set(String(x),x)}
  }
  for(const e of roots)all.set(String([e,1n]),[e,1n]);
  return {roots,values:[...all.values()]};
}

function fiveCharts(pool) {
  const result=compatibleSubsets(pool,5), charts=new Map();
  const [r,p,q]=result.roots;
  const scale=gcd(pool.roots[1]-pool.roots[0],pool.roots[2]-pool.roots[0]);
  const lcm=(a,b)=>a/gcd(a,b)*b;
  for (const tuple of result.terminal) {
    const [gn,gd]=tuple.first.map(BigInt);
    const bound=(gn-1n)/(q*gd);
    for (let j=1n;j<=bound;j++) {
      const [u,h]=rational(gn,gd*j);
      const offsets=[u,u-p*h,u-q*h],step=offsets.reduce(lcm,1n);
      const abc=offsets.map(d=>step/d);
      const marks=[];
      for (const [v,w] of pool.values) {
        const [n,d]=rational(v-r*w,scale*w);
        const top=n*h-u*d,bottom=d*step;
        if (top<=0n || top%bottom!==0n) continue;
        const x=top/bottom,y2=abc.reduce((a,c)=>a*(c*x+1n),1n),y=isqrt(y2);
        if (y*y===y2) marks.push([x,y]);
      }
      if (marks.length>=5) {
        marks.sort((a,b)=>a[0]<b[0]?-1:1);
        charts.set(String(abc),{coefficients:abc.map(String),marks:marks.map(row=>row.map(String))});
      }
    }
  }
  return [...charts.values()];
}

function summarize(input) {
  const zero=()=>Array(7).fill(0);
  const out={rows:0,split:0,input_abscissas:0,base_coordinates:0,expanded_coordinates:0,
    base_counts:zero(),expanded_counts:zero(),five_charts:[]};
  for (const line of input.trimEnd().split('\n')) {
    const [label,curve,points]=line.split(' ');
    const abc=parseList(curve), xs=parseList(points);
    out.rows++;
    const roots=exhaustiveRoots(abc);
    if (!roots) continue;
    assert.deepEqual(roots,getRoots(abc,xs),label+' two independent root computations');
    out.split++;
    out.input_abscissas+=xs.length;
    const base=translatePool(roots,xs), expanded=expandedPool(roots,xs);
    out.base_coordinates+=base.values.length;
    out.expanded_coordinates+=expanded.values.length;
    for (const [pool,counts] of [[base,out.base_counts],[expanded,out.expanded_counts]]) {
      const result=compatibleSubsets(pool,6);
      result.counts.forEach((count,i)=>{counts[i]+=count});
      if (pool===expanded && result.counts[5]) {
        for (const entry of fiveCharts(pool)) out.five_charts.push({label,...entry});
      }
    }
  }
  return out;
}
module.exports={summarize,fiveCharts};
if (require.main===module) {
  const data=process.argv[2];
  if (!data) throw Error('Usage: node cremona-origin-census.cjs <path-to-ecdata>');
  const receipt=require('./cremona-origin-results.json');
  for (const input of receipt.inputs) {
    const bytes=readFileSync(join(data,input.path));
    const hash=createHash('sha1').update('blob '+bytes.length+'\0').update(bytes).digest('hex');
    assert.equal(hash,input.git_blob,input.path);
    assert.deepEqual(summarize(bytes.toString('ascii')),input.result,input.path);
  }
  console.log('Verified all',receipt.inputs.length,'pinned data files.');
}
