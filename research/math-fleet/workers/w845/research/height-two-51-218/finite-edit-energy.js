"use strict";
const fs=require("node:fs");
function readWitness(path){
 const q=JSON.parse(fs.readFileSync(path,"utf8")),T=10080,sg=[1,1,-1,1,-1,1,-1,-1];
 if(q.period!==T||q.geometric_ratios_weights_2_to_9.join(",")!==sg.join(","))throw Error("wrong cofactor");
 const decode={a:-2,b:-1,"0":0,c:1,d:2},p=Array.from(q.product_numerator,x=>decode[x]);
 if(p.length!==T-44||p.some(v=>!Number.isInteger(v)))throw Error("invalid product numerator");
 let r=p.slice();for(let w=2;w<=9;w++){const next=Array(r.length+w).fill(0);for(let i=0;i<r.length;i++){next[i]+=r[i];next[i+w]-=sg[w-2]*r[i];}r=next;}
 const first=r.map(v=>v===1?"+":v===-1?"-":"?").join("");
 if(first!==q.first_row_period||first.length!==T||first.includes("?")||first[0]!=="+")throw Error("unverified raw block");
 const counts=Array(5).fill(0);for(let i=0;i<T;i++)counts[(p[i]||0)+2]++;if(counts.join(",")!=="110,2488,5002,2372,108")throw Error("wrong witness");
 return p;
}
function circularGram(P,end,T=10080,sign=1){const v=new Int32Array(T);v.set(P);const g=new Int32Array(end+1);for(let j=0;j<=end;j++){let z=0;for(let n=0;n<T-j;n++)z+=v[n]*v[n+j];for(let n=T-j;n<T;n++)z+=sign*v[n]*v[n+j-T];g[j]=z;}return g;}

function noDenominatorPoles(P,g,T=10080){
 const signs=[1,1,-1,1,-1,1,-1,-1];
 const ds=[];for(let d=1;d<=18;d++)if(signs.some((s,k)=>s===1?(k+2)%d===0:d%2===0&&(k+2)%d===d/2))ds.push(d);
 function mob(n){let z=1;for(let p=2;p*p<=n;p++)if(n%p===0){n/=p;z=-z;if(! (n%p))return 0;}return n>1?-z:z;}
 const remove=ds.map(d=>{let ram=Array.from({length:d},(_,j)=>{let v=0;for(let a=1;a<=d;a++)if(!(d%a)&&!(j%a))v+=a*mob(d/a);return v;});
 let m=Array(d).fill(0);for(let i=0;i<P.length;i++)m[i%d]+=P[i];return ram.map((_,j)=>{let v=0;for(let a=0;a<d;a++)for(let b=0;b<d;b++)v+=m[a]*m[b]*ram[(j+a-b+d)%d];return v;});});return{ds,g:g.map((x,j)=>T*x-remove.reduce((a,v)=>a+v[j%v.length],0))};}
function certifyPrediction(g,checkpoints,bits=256){
 const Q=1n<<BigInt(bits),scale=Q*Q,n=Math.max(...checkpoints),G=g.slice(0,n+1).map(BigInt),abs=x=>x<0n?-x:x,marked=new Set(checkpoints),rows=[];
 let a=[Q],radius=0n,R=0n,S=Q,minE=Q*G[0],E=minE;
 for(let k=1;k<=n;k++){
   let h=0n;for(let i=0;i<k;i++)h+=a[i]*G[k-i];if(E<=0n)throw Error("nonpositive predictor pivot");
   const next=Array(k+1);next[0]=Q;let newE=Q*G[0],norm=Q;
   for(let i=1;i<=k;i++){const v=(a[i]??0n)-h*a[k-i]/E;next[i]=v;newE+=v*G[i];norm+=abs(v);}
   radius+=(abs(h)*radius+E-1n)/E+BigInt(k)*G[0];a=next;E=newE;
   if(radius>R)R=radius;if(norm>S)S=norm;if(E<minE)minE=E;
   if(marked.has(k)){let cost=BigInt(k+1)*S*R;let lower=(minE*Q-cost)*1000n/scale,upper=(E*Q+S*R)*1000n/scale+1n;rows.push({degree:k,lower_thousandths:Number(lower),trial_upper_thousandths:Number(upper),gram_zero:Number(G[0]),scale_bits:bits,orthogonality_bound_scaled:R.toString(),row_l1_bound_scaled:S.toString()});}
 }
 return rows;
}
function singleEdits(g,eta,T,scale){
 function at(n){n=Math.abs(n);let s=eta===-1&&Math.floor(n/T)%2?-1:1;n%=T;if(n>T/2){n=T-n;s*=eta;}return s*g[n];}
 const out=[];for(let w=2;w<=9;w++){const s=[1,1,-1,1,-1,1,-1,-1][w-2],period=(eta===-1?2:1)*T/w;let min=Infinity,index=[];
 for(let j=1;j<=period;j++){let d=j*w,a=-2*(j%2?s:1),v=9*at(0)+2*a*at(d)-2*a*s*at(d+w)-8*s*at(w);
 if(v<min){min=v;index=[];}if(v===min)index.push(j);}out.push({weight:w,min_numerator:min,scale,indices:index});}return out;}
function main(path){
 const P=readWitness(path),T=10080,checkpoints={cyclic:[3120,3121,3916,3917],clean:[3067,3068,3867,3868],negative:[2991,2992,3857,3858]};
 const cyc=Array.from(circularGram(P,T/2,T,1)),negative=Array.from(circularGram(P,T/2,T,-1)),clean=noDenominatorPoles(P,cyc,T);
 const rows={};for(let [name,g,eta,unit] of [["cyclic",cyc,1,1],["clean",clean.g,1,T],["negative",negative,-1,1]]){
   const maxCorr=Math.max(...g.slice(1).map(Math.abs));
   if(100*maxCorr>21*g[0])throw Error("sparse coherence bound");
   const raw=certifyPrediction(g,checkpoints[name],256);
   rows[name]={scale:unit,energy_numerator:g[0],max_off_diagonal_numerator:maxCorr,
     prediction:raw.map(z=>({degree:z.degree,lower_thousandths:Math.floor(z.lower_thousandths/unit),upper_thousandths:Math.ceil(z.trial_upper_thousandths/unit)})),
     single_flip_minimum:singleEdits(g,eta,T,unit).map(z=>({w:z.weight,numerator:z.min_numerator}))};
 }
 return {period:T,baseline_energy:5732,ternary_energy:4860,denominator_pole_orders:clean.ds,rows};
}
if(require.main===module)console.log(JSON.stringify(main(process.argv[2]),null,2));
