import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';

function replay(trace,rows) {
  const orbit=[0,1,1,0,2,3,3,1,3,3,1,0,0];
  const V=Array.from({length:13},(_,i)=>i);
  const edges=V.flatMap(i=>V.filter(j=>i<j&&(rows[i]>>j&1)).map(j=>[i,j]));
  const sum=xs=>xs.reduce((a,b)=>a+b,0n);
  const abs=x=>x<0n?-x:x;
  const ok=(x,m)=>{if(!x)throw Error(m)};
  const full=v=>orbit.map(k=>v[k]);
  const mix=(v,c)=>V.map(i=>sum(v.map((x,k)=>x[i]*c[k])));
  const U=x=>sum(edges.map(([i,j])=>x[i]*x[j]));
  const B=(x,y)=>sum(edges.map(([i,j])=>x[i]*y[j]+x[j]*y[i]));
  const samples=[[1n,2n,3n,5n],[0n,1n,2n,0n],[1n,1n,1n,1n]];
  const count={split:0,average:0,heavy:0,policy:0,transfer:0,triangularControls:0,
    orderedControls:0,anchorCornerDistances:0,rationalPolicySelectors:0,rationalTransferredSelectors:0,
    transferredSelectorsWithClipping:0,offCenterSamplesWithPositiveL1:0};
  let next=0,maxDepth=0,maxD=0n,minPolicySlack=null,minTransferSlack=null;
  function select(W,d,m,p) {
    ok(Number.isInteger(m)&&0<=m&&m<8192&&Number.isInteger(p)&&0<=p&&p<13&&!(m>>p&1),'invalid mask/pivot');
    const selected=sum(W.filter((_,i)=>m>>i&1)),r=d-2n*selected;
    const X=W.map((x,i)=>i===p?r:(m>>i&1?2n*x:0n));
    ok(r>=0n&&r<=2n*W[p]&&sum(X)===d&&X.every((v,i)=>0n<=v&&v<=2n*W[i]),'invalid original box or mass');
    return X;
  }
  function walk(V4,d,depth) {
    const [op,m,p]=trace[next++];
    maxDepth=Math.max(maxDepth,depth);if(d>maxD)maxD=d;
    const W=V4.map(full);ok(W.every(w=>sum(w)===d),'unnormalized physical corner');
    if(op==='S'){
      ok(Number.isInteger(m)&&Number.isInteger(p)&&0<=m&&m<p&&p<4,'split');
      count.split++;
      const mid=V4[m].map((z,i)=>z+V4[p][i]),scaled=V4.map(row=>row.map(v=>2n*v));
      for(const replacement of [m,p]){
        const child=scaled.slice();child[replacement]=mid;walk(child,d*2n,depth+1);
      }
      return;
    }
    if(op==='A'){count.average++;return}
    if(op==='I'){count.heavy++;return}
    if(op==='P'){
      count.policy++;
      const X=W.map(w=>select(w,d,m,p));
      const table=X.map((x,i)=>X.map((y,j)=>{
        const b=B(x,y);count.orderedControls++;
        if(j<=i){const slack=3n*d*d-20n*b;
          ok(slack>=1n,'policy strict triangular control');
          if(minPolicySlack===null||slack<minPolicySlack)minPolicySlack=slack;
          count.triangularControls++;
        }
        return b;
      }));
      for(const alpha of samples){
        const M=sum(alpha),w=mix(W,alpha),x=mix(X,alpha);
        ok(sum(w)===d*M&&sum(x)===d*M&&x.every((t,i)=>0n<=t&&t<=2n*w[i]),'physical policy fit');
        ok(2n*U(x)===sum(alpha.map((a,i)=>sum(alpha.map((b,j)=>a*b*table[i][j])))),'original edge bilinear expansion');
        ok(40n*U(x)<=(3n*d*d-1n)*M*M,'explicit unordered policy margin');
        count.rationalPolicySelectors++;
      }
      return;
    }
    ok(op==='T','unknown leaf');count.transfer++;
    const center=V.map(i=>sum(W.map(w=>w[i]))),z=8n*d,anchor=select(center,4n*d,m,p),e=2n*U(anchor);
    const distances=W.map(w=>sum(w.map((v,i)=>abs(4n*v-center[i]))));
    for(const L of distances){
      const slack=6n*z*z-160n*(e+L*z);
      ok(slack>=1n,'transfer strict corner budget');count.anchorCornerDistances++;
      if(minTransferSlack===null||minTransferSlack>slack)minTransferSlack=slack;
    }
    for(const alpha of samples){
      const M=sum(alpha),T=z*M,Wv=mix(W,alpha).map(t=>8n*t),source=anchor.map(x=>M*x);
      const centered=center.map(c=>2n*M*c);
      const distance=sum(Wv.map((w,i)=>abs(w-centered[i])));
      ok(distance<=2n*sum(alpha.map((q,j)=>q*distances[j])),'L1 convexity');
      if(distance)count.offCenterSamplesWithPositiveL1++;
      const clip=Wv.map((w,i)=>w<source[i]?w:source[i]),loss=T/2n-sum(clip),F=T/2n+loss;
      ok(2n*loss<=distance&&F>0n,'half-L1 deficit');
      if(loss)count.transferredSelectorsWithClipping++;
      const selected=clip.map((c,i)=>c*F+loss*(Wv[i]-c));
      ok(sum(Wv)===T&&sum(selected)*2n===T*F&&selected.every((t,i)=>0n<=t&&t<=Wv[i]*F),'transferred physical capacity and mass');
      const cost=U(selected);
      ok(2n*cost*z*z<=e*T*T*F*F+loss*T*F*F*z*z,'native ordered transfer budget');
      ok(320n*z*z*cost<=(6n*z*z-1n)*T*T*F*F,'explicit original unordered transfer margin');
      count.rationalTransferredSelectors++;
    }
  }
  walk([[1n,0n,0n,0n],[0n,1n,0n,0n],[0n,0n,4n,0n],[0n,0n,0n,1n]],4n,0);
  ok(next===trace.length&&count.split+1===count.policy+count.average+count.heavy+count.transfer,'trace coverage');
  return {nodes:next,maxDepth,maxCellDenominator:String(maxD),...count,
    minimumPolicyIntegerSlack:String(minPolicySlack),minimumTransferIntegerSlack:String(minTransferSlack),
    rationalBarycentricNumerators:samples.map(a=>a.map(Number))};
}

const get=n=>readFileSync(new URL(n,import.meta.url),'utf8');
const sha=t=>createHash('sha256').update(t).digest('hex');
const input=get('subdivision.json'),guard=get('../../c00-sharpness/C00PrimitiveGuard.lean');
if(sha(input)!=='29c1802d37dce14741e3fffefb8d62a832fd74b65dbceda581fed6efa7e4b45c'||
   sha(guard)!=='680f3e5fcf2698f80a6c54912f2a59456f084c0c6ee78410326302b82b34324b')throw Error('source digest');
const rows=[...guard.match(/def rowMask[\s\S]*?\| _ => 0/)[0].matchAll(/\| (\d+) => (\d+)/g)].map((m,i)=>{if(+m[1]!==i)throw Error('row');return +m[2]});
console.log(JSON.stringify(replay(JSON.parse(input),rows),null,2));
