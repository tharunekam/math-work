function projectedWalk(p,e,cap=50){
 const n=p**e,mod=x=>(x%n+n)%n,pack=g=>g.reduce((a,b)=>a*n+b,0),id=[1,0,0,1],one=pack(id);
 const mul=(g,h)=>[mod(g[0]*h[0]+g[1]*h[2]),mod(g[0]*h[1]+g[1]*h[3]),mod(g[2]*h[0]+g[3]*h[2]),mod(g[2]*h[1]+g[3]*h[3])];
 const G=[],at=new Map();for(let a=0;a<n;++a)for(let b=0;b<n;++b)for(let c=0;c<n;++c)for(let d=0;d<n;++d){if(mod(a*d-b*c)!==1)continue;at.set(pack([a,b,c,d]),G.length);G.push([a,b,c,d]);}
 const gen=[[0,n-1,1,0],[0,1,n-1,0],[1,1,0,1],[1,n-1,0,1]];
 const moves=G.map(g=>gen.map(s=>at.get(pack(mul(g,s)))));
 function quotient(H){
   const labels=new Int32Array(G.length).fill(-1),reps=[];
   for(let i=0;i<G.length;++i){if(labels[i]>=0)continue;const z=reps.length;reps.push(i);for(const h of H){const k=at.get(pack(mul(h,G[i])));if(labels[k]>=0)throw Error('coset overlap');labels[k]=z;}}
   const step=reps.map(i=>moves[i].map(j=>labels[j])),w=Array(reps.length).fill(0n);w[labels[at.get(one)]]=1n;
   return {labels,step,w};
 }
 const charts=[],eigen=[],linCombination=(R,a,Z,b)=>R.map((v,i)=>v*a+Z[i]*b);
 let coarse=null,mode;
 if(e===1){
   if(p<3)throw Error('use a larger odd prime for split frame');
   mode='signed split torus';const inv=x=>{for(let i=1;i<p;i++)if(x*i%p===1)return i;throw Error('inverse');};
   const pow=(x,k)=>{let y=1;while(k){if(k&1)y=y*x%p;x=x*x%p;k>>=1;}return y;};
   let h=p-1;while(h%2===0)h/=2;const units=[];for(let x=1;x<p;x++)if(pow(x,h)===1)units.push(x);
   const lines=Array.from({length:p},(_,a)=>[1,a]).concat([[0,1]]);
   for(let i=0;i<lines.length;i++)for(let j=i+1;j<lines.length;j++){
     const [a,c]=lines[i],[b,d]=lines[j],di=inv(mod(a*d-b*c)),v=[a,b,c,d],vi=[mod(di*d),mod(-di*b),mod(-di*c),mod(di*a)];
     charts.push(quotient(units.map(x=>mul(v,mul([x,0,0,inv(x)],vi)))));
   }
   const L=charts.length;for(const [a,b] of [[L*h,1],[L,1],[L*(p-1+h),p],[L*(p-1),p+1],[L*(p-1+2*h),p+1]])if(!eigen.some(([v,w])=>v*BigInt(b)===BigInt(a)*w))eigen.push([BigInt(a),BigInt(b)]);
 }else{
   if(Math.floor(e/2)!==1)throw Error('this compact verifier uses the single additive level');
   mode='deep congruence planes';const d=p**Math.ceil(e/2),vec=[];
   for(let x=0;x<p;x++)for(let y=0;y<p;y++)for(let z=0;z<p;z++)vec.push([[x,y,z],[mod(1+d*x),d*y,d*z,mod(1-d*x)]]);
   coarse=quotient(vec.map(v=>v[1]));
   for(let a=0;a<p;a++)for(let b=0;b<p;b++)for(let c=0;c<p;c++){
    if([a,b,c].find(v=>v)!==1)continue;
    charts.push(quotient(vec.filter(([[x,y,z]])=>(a*x+b*y+c*z)%p===0).map(v=>v[1])));
   }
 }
 const all=coarse?charts.concat([coarse]):charts,zero=()=>Array(G.length).fill(0n);
 const back=W=>{const y=zero();for(let q=0;q<charts.length;q++){const lab=charts[q].labels,w=W[q];for(let i=0;i<G.length;i++)y[i]+=w[lab[i]];}return y;};
 const Aop=z=>back(charts.map(({labels,step})=>{const w=Array(step.length).fill(0n);for(let i=0;i<G.length;i++)w[labels[i]]+=z[i];return w;}));
 const hist=[];let prior=0,maxMass=0n;
 for(let d=0;d<=cap;d++){
   let y=back(charts.map(q=>q.w)),z;
   if(coarse){const den=BigInt(p*p),s=BigInt(p+1);z=y.map((w,i)=>{const v=w-s*coarse.w[coarse.labels[i]];if(v<0n||v%den)throw Error('plane divisibility');return v/den;});}
   else{z=zero();let den=1n;for(const [a,b] of eigen){z=linCombination(z,a,y,b);y=linCombination(y,a,Aop(y),-b);den*=a;}
     z=z.map(v=>{if(v<0n||v%den)throw Error('split inverse integrality');return v/den;});}
   const mass=z.reduce((v,w)=>v+w,0n);if(mass!==5n**BigInt(d))throw Error('five-mark walk mass');
   const pop=z.filter(v=>v>0n).length;hist.push(pop-prior);prior=pop;if(pop===G.length){maxMass=mass;break;}
   for(const q of all){const w=q.w.slice();for(let i=0;i<q.w.length;i++)for(const j of q.step[i])w[j]+=q.w[i];q.w=w;}
 }
 if(!maxMass)throw Error('cap insufficient');
 return {n,group:G.length,mode,directions:charts.length,positionsPerDirection:charts[0].w.length,scalarQuotient:coarse?.w.length??null,rationalEigenvalues:eigen.map(([a,b])=>a+'/'+b),lastWalkMass:maxMass.toString(),signedLayers:hist};
}

const cfg=[[3,1],[5,1],[7,1],[11,1],[2,2],[2,3],[3,2],[5,2],[3,3],[13,1],[7,2]];
const outputs=cfg.map(([p,e])=>projectedWalk(p,e));
const fs=require('node:fs'),p=require('node:path');
const archive=fs.readFileSync(p.join(__dirname,'../enumeration/signed-sphere-polynomials-2-1024.csv'),'utf8').trim().split('\n').slice(1);
const table=new Map(archive.map(s=>{const [n,...h]=s.split(',').map(Number);return [n,h];}));
if(outputs.some(z=>JSON.stringify(z.signedLayers)!==JSON.stringify(table.get(z.n))))throw Error('independent signed group polynomial mismatch');
console.log(JSON.stringify(outputs,null,2));
