const experiment = function experiment(){
 const mod=(a,p)=>(a%p+p)%p,mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c],add=([a,b],[c,d])=>[a+c,b+d],norm=([a,b])=>a*a+b*b,sub=([a,b],[c,d])=>[a-c,b-d];
 function gcd(a,b){while(b)[a,b]=[b,a%b];return a<0n?-a:a}
 function inv(a,p){let b=p,x=1n,y=0n;a=mod(a,p);while(b){let q=a/b;[a,b]=[b,a%b];[x,y]=[y,x-q*y]}if(a!==1n)throw Error("inverse");return mod(x,p)}
 function round(a,b){return a<0n?-round(-a,b):(2n*a+b)/(2n*b)}
 function center(z,G){const [a,b]=G,[x,y]=z,N=norm(G);return sub(z,mul(G,[round(x*a+y*b,N),round(y*a-x*b,N)]))}
 function gg(a,b){while(norm(b)){const r=center(a,b);a=b;b=r;}return a}
 const sets=[[[5,13,17,29,37],[61,73,97,109,157]],[[5,13,17,29,37],[601,613,661,673,757]],[[101,109,113,137,149],[1201,1213,1237,1249,1297]]],tags=[];
 for(let b=0;b<32;b++){const bs=Array.from({length:5},(_,i)=>(b>>i)&1);if(bs.reduce((a,b)=>a+b,0)%2)continue;for(let j=0;j<243;j++){let z=j,ts=[];for(let k=0;k<5;k++){ts.push(z%3);z=Math.floor(z/3)}if(ts.filter(x=>x!==0).length<=2)tags.push([...bs,...ts]);}}
 const cases=[],coordinates=[];
 for(const [bi,tr] of sets){const pp=[...bi,...tr].map(BigInt),slots=pp.map((p,i)=>{let root=1n;while(mod(root*root+1n,p)!==0n)root++;let a=1n,b=1n;outer:for(let x=1n;x*x<p;x++)for(let y=1n;x*x+y*y<=p;y++)if(x*x+y*y===p){a=x;b=mod(x+y*root,p)===0n?y:-y;break outer}if(norm([a,b])!==p||mod(a+b*root,p)!==0n)throw Error("prime");let w=1n;if(i>=5){w=2n;while(mod(w*w+w+1n,p)!==0n)w++;}return {p,root,G:[a,b],vals:i<5?[0n,1n]:[1n,w,mod(w*w,p)]};});
 const P=pp.reduce((a,b)=>a*b,1n),PB=pp.slice(0,5).reduce((a,b)=>a*b,1n),G=slots.reduce((a,s)=>mul(a,s.G),[1n,0n]);
 const points=tags.map(tag=>{let x=0n;for(let i=0;i<10;i++){const {p,vals}=slots[i],M=P/p;x+=vals[tag[i]]*M*inv(M,p)}let z=center([mod(x,P),0n],G),z2=[0n,0n],g=[1n,0n];for(let i=0;i<10;i++){const {p,root,vals,G:gi}=slots[i];let q=mod((vals[tag[i]]-z2[0]-z2[1]*root)*inv(g[0]+g[1]*root,p),p);z2=add(z2,mul(g,[q,0n]));g=mul(g,gi);z2=center(z2,g)}if(z[0]!==z2[0]||z[1]!==z2[1])throw Error("CRT");for(let i=0;i<10;i++){const {p,root,vals}=slots[i];if(mod(z[0]+root*z[1],p)!==vals[tag[i]])throw Error("tag")}return {tag,z};});
 points.sort((a,b)=>norm(a.z)<norm(b.z)?-1:norm(a.z)>norm(b.z)?1:a.tag.join("").localeCompare(b.tag.join("")));
 coordinates.push({blocks:[bi,tr],nearest512:points.slice(0,512).map(x=>({tag:x.tag,xy:x.z.map(String)}))});
 const product=(mask,start=0,end=10)=>pp.reduce((r,p,i)=>i>=start&&i<end&&(mask&(1<<i))?r*p:r,1n);
 for(const n of [16,32,64,128,256])for(const partition of ["alternating","radial"]){let A=[],B=[];for(let i=0;i<2*n;i++)(partition==="alternating"?i%2:i>=n?1:0)?B.push(points[i]):A.push(points[i]);
 let hist=new Map(),hist2=new Map(),g=0n,max=0n,byNorm=new Map();
 for(const a of A)for(const b of B){const v=sub(a.z,b.z),t=norm(v),t2=norm(a.z)+norm(b.z)-2n*(a.z[0]*b.z[0]+a.z[1]*b.z[1]);if(t===0n||t!==t2)throw Error("distance");let mask=0;for(let i=0;i<10;i++)if(a.tag[i]===b.tag[i])mask|=1<<i;if(!(mask&31)||!(mask&992)||t%product(mask))throw Error("divisor");const key=t.toString();hist.set(key,(hist.get(key)||0)+1);const k2=t2.toString();hist2.set(k2,(hist2.get(k2)||0)+1);g=gcd(g,t);if(t>max)max=t;const vv=v[0]<0n||v[0]===0n&&v[1]<0n?[-v[0],-v[1]]:v;const vs=vv.join(",");if(!byNorm.has(key))byNorm.set(key,new Map());let m=byNorm.get(key);if(m.has(vs)&&m.get(vs).mask!==mask)throw Error("support");m.set(vs,{v:vv,mask});}
 for(const [k,c] of hist)if(hist2.get(k)!==c)throw Error("hist");
 let collisions=0,oldSameSupportCertified=0,newSameSupportCertified=0,groups=0,exactGcdGain=0,weightedStrict=0;
 for(const [ts,m] of byNorm){const t=BigInt(ts),Q=gcd(P,t),QB=gcd(PB,t),arr=[...m.values()];for(const s of new Set(arr.map(x=>x.mask))){groups++;const U=product(s),UB=product(s,0,5);if(P>2n*t**3n)oldSameSupportCertified++;if((P/U)*Q**3n>2n*t**3n||(PB/UB)*Q>2n*t){newSameSupportCertified++;if(arr.filter(x=>x.mask===s).length!==1)throw Error("singleton")}}
 for(let i=0;i<arr.length;i++)for(let j=0;j<i;j++){collisions++;const a=arr[i],b=arr[j],D=product(a.mask^b.mask),U=product(a.mask|b.mask),UB=product(a.mask|b.mask,0,5),C=Q/D,G0=norm(gg(a.v,b.v)),T=t/G0;if(G0%C||t%G0||P/U>2n*T**3n||PB/UB>2n*T||D*2n*t*QB<PB*Q||D**3n*2n*t**3n<P*Q**2n)throw Error("collision");if(G0>C)exactGcdGain++;if(P*Q**2n>2n*t**3n||PB*Q>2n*t*QB)weightedStrict++;}}
 cases.push({primeBlocks:[bi,tr],n,partition,actualPalette:hist.size,primitive:g===1n,maxSquaredNorm:max.toString(),groups,oldSameSupportCertified,newSameSupportCertified,collisions,exactGcdGain,weightedStrict});
 }}
 const summary={cases:cases.length,pairs:cases.reduce((s,x)=>s+x.n*x.n,0),primitive:cases.filter(x=>x.primitive).length,groups:cases.reduce((s,x)=>s+x.groups,0),old:cases.reduce((s,x)=>s+x.oldSameSupportCertified,0),new:cases.reduce((s,x)=>s+x.newSameSupportCertified,0),collisions:cases.reduce((s,x)=>s+x.collisions,0),gcdGain:cases.reduce((s,x)=>s+x.exactGcdGain,0),weightedStrict:cases.reduce((s,x)=>s+x.weightedStrict,0),minima:Object.fromEntries([16,32,64,128,256].map(n=>[n,Math.min(...cases.filter(x=>x.n===n).map(x=>x.actualPalette))]))};return {summary,cases,coordinates};
};
console.log(JSON.stringify(experiment(),null,2));
