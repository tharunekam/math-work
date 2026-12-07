'use strict';
function requireTrue(v,label){if(!v)throw Error(label);}
const mod=(a,p)=>((a%p)+p)%p;
function inverse(a,p){let b=1,k=p-2;while(k){if(k%2)b=mod(b*a,p);a=mod(a*a,p);k=Math.floor(k/2);}return b;}
function linearRank(rows,p){
  if(!rows.length)return 0;
  const m=rows.map(row=>row.slice());let r=0;
  for(let i=0;i<m[0].length&&r<m.length;i++){
    let piv=r;while(piv<m.length&&!m[piv][i])piv++;
    if(piv===m.length)continue;
    [m[r],m[piv]]=[m[piv],m[r]];
    const inv=inverse(m[r][i],p);for(let j=i;j<m[r].length;j++)m[r][j]=mod(m[r][j]*inv,p);
    for(let u=r+1;u<m.length;u++){
      const coeff=m[u][i];for(let j=i;j<m[r].length;j++)m[u][j]=mod(m[u][j]-coeff*m[r][j],p);
    }
    r++;
  }
  return r;
}
const feature=[[1,0,0],[1,0,1],[1,0,2],[1,1,0],[1,1,1],[1,2,3],[1,4,3]];
const allMasks=(1<<feature.length)-1;let samplesChecked=0,subsetsChecked=0,minFraction=[1,1];
for(let mask=1;mask<=allMasks;mask++){
  const list=feature.filter((_,i)=>mask>>i&1),n=list.length;let good=0;
  for(const a of list)for(const b of list)for(const c of list){
    const rows=[a,b,c],r=linearRank(rows,5),covered=list.filter(v=>linearRank([...rows,v],5)===r).length;
    if(2*covered>=n)good++;
  }
  requireTrue(8*good>=n**3,'random span lemma');
  if(good*minFraction[1]<n**3*minFraction[0])minFraction=[good,n**3];
  subsetsChecked++;samplesChecked+=n**3;
}
const p=2017,A=7,B=7,radix=41,n=A*B,L=4,q=41;
const multipliers=[1,inverse(2,p),p-1];
const digits=Array.from({length:n},(_,i)=>[i%A,Math.floor(i/A)]);
const chart=digits.map(z=>z[1]),vals=multipliers.map(mul=>digits.map(([a,b])=>mod(mul*(a+radix*b),p)));
const ix=vals.map(numbers=>new Map(numbers.map((x,i)=>[x,i])));
const f=(x,y,z)=>{const a=chart[x],b=chart[y],c=chart[z];return mod(a+b+c+a*b+2*b*c+3*a*c+4*a*b*c,p);};
function hash(x,y,z){let h=(Math.imul(x+7,73856093)^Math.imul(y+3,19349663)^Math.imul(z+2,83492791))>>>0;return (h^(h>>>11))>>>0;}
const T=new Uint8Array(n**3),idx=(x,y,z)=>(x*n+y)*n+z;
let mass=0;
for(let x=0;x<n;x++)for(let y=0;y<n;y++)for(let z=0;z<n;z++)if(hash(x,y,z)%11>=3){T[idx(x,y,z)]=1;mass++;}
const directions=[];
for(let axis=0;axis<3;axis++){
  let bad=0,rows=0;
  for(let u=0;u<n;u++)for(let v=0;v<n;v++){
    const pts=[];
    for(let t=0;t<n;t++){const v3=axis===0?[t,u,v]:axis===1?[u,t,v]:[u,v,t];if(T[idx(...v3)])pts.push([vals[axis][t],f(...v3)]);}
    if(pts.length){rows++;if(pts.length>=3){
      const slope=mod((pts[1][1]-pts[0][1])*inverse(mod(pts[1][0]-pts[0][0],p),p),p);
      if(pts.some(([x,y])=>mod(y-pts[0][1]-slope*(x-pts[0][0]),p)!==0))bad++;
    }}
  }
  requireTrue(rows===bad,'every contributing fiber genuinely nonlinear');
  directions.push({axis,originalRows:rows,nonaffine:bad});
}
let xAnchor,best=-1;
for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)if(chart[a]!==chart[b]){
  let hit=0;for(let y=0;y<n;y++)for(let z=0;z<n;z++)hit+=T[idx(a,y,z)]*T[idx(b,y,z)];
  if(hit>best){best=hit;xAnchor=[a,b];}
}
const C=(y,z)=>T[idx(xAnchor[0],y,z)]*T[idx(xAnchor[1],y,z)];
const commonX=best;let yAnchor;best=-1;
for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)if(chart[a]!==chart[b]){
  let h=0;for(let z=0;z<n;z++)h+=C(a,z)*C(b,z);
  if(h>best){best=h;yAnchor=[a,b];}
}
const Dz=z=>C(yAnchor[0],z)*C(yAnchor[1],z);
const weight=(anchors,x)=>{
  const a=chart[anchors[0]],b=chart[anchors[1]],d=inverse(mod(b-a,p),p);
  return [mod((b-chart[x])*d,p),mod((chart[x]-a)*d,p)];
};
const lw=digits.map((_,x)=>weight(xAnchor,x)),rw=digits.map((_,y)=>weight(yAnchor,y));
const model=(x,y,z)=>{let v=0;for(let i=0;i<2;i++)for(let j=0;j<2;j++)v=mod(v+mod(lw[x][i]*rw[y][j],p)*f(xAnchor[i],yAnchor[j],z),p);return v;};
let reconstructed=0;
const hits=new Uint8Array(n**3);
for(let x=0;x<n;x++)for(let y=0;y<n;y++)for(let z=0;z<n;z++)if(T[idx(x,y,z)]&&C(y,z)&&Dz(z)){
  requireTrue(model(x,y,z)===f(x,y,z),'anchored reconstruction');hits[idx(x,y,z)]=1;reconstructed++;
}
const slopes=[1,2,-1],starts=[];
for(let a=0;a<3;a++){
  let all=0;const good=[];
  for(let base=0;base<p;base++){
    const line=Array.from({length:L},(_,k)=>ix[a].get(mod(base+k*q,p)));
    const seen=line.map((v,k)=>v===undefined?null:mod(chart[v]-slopes[a]*k,p)).filter(x=>x!==null);
    requireTrue(!seen.length||seen.every(c=>c===seen[0]),'all-translates Freiman slope');
    if(seen.length)all++;
    if(line.every(v=>v!==undefined))good.push({base,line});
  }
  starts.push(good);directions[a].nonemptyStepTranslates=all;directions[a].fullStepTranslates=good.length;
}
let winning=null,boxCount=-1;
for(const x of starts[0])for(const y of starts[1])for(const z of starts[2]){
  let t=0;for(const i of x.line)for(const j of y.line)for(const k of z.line)t+=hits[idx(i,j,k)];
  if(t>boxCount){boxCount=t;winning=[x,y,z];}
}
const corners=[];
for(let i=0;i<2;i++)for(let j=0;j<2;j++)for(let k=0;k<2;k++)
  corners.push(model(winning[0].line[i],winning[1].line[j],winning[2].line[k]));
function tensor(x,y,z){let ans=0,l=0;for(let i=0;i<2;i++)for(let j=0;j<2;j++)for(let k=0;k<2;k++)
  ans=mod(ans+corners[l++]*(i?x:1-x)*(j?y:1-y)*(k?z:1-z),p);return ans;}
let audited=0;for(let x=0;x<L;x++)for(let y=0;y<L;y++)for(let z=0;z<L;z++){
  const orig=[winning[0].line[x],winning[1].line[y],winning[2].line[z]];
  requireTrue(tensor(x,y,z)===f(...orig),'single true trilinear');if(hits[idx(...orig)])audited++;
}
requireTrue(boxCount===audited&&12*(A-1)<2*radix&&6*((A-1)+radix*(B-1))<p,'real order six domain');
const result={rank_three_sampling:{field:5,nonemptySubsets:subsetsChecked,sampleTuples:samplesChecked,smallestObservedCoveredHalfProbability:minFraction},nonproduct_three_axis_example:{p,rankX:2,rankY:2,radix,alphabet:[A,B],admissibleTriples:n**3,retainedDomainSize:mass,nonaffineFiberCounts:directions,anchorsX:xAnchor.map(i=>vals[0][i]),commonYZ:commonX,anchorsY:yAnchor.map(i=>vals[1][i]),commonZ:best,reconstructedPoints:reconstructed,sharedPhysicalStep:q,boxWidth:L,winningTranslates:winning.map(x=>x.base),singleTensorCorners:corners,agreementInExtractedSetOnBox:audited,boxVolume:L**3}};
console.log(JSON.stringify(result,null,2));
