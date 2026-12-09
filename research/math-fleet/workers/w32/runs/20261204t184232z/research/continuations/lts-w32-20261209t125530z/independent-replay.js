const fs=require('fs');
function replay(compact,skew){
 const N=([x,y])=>x*x+y*y,D=([x,y],[u,v])=>x*u+y*v,cross=([x,y],[u,v])=>x*v-y*u,sub=([x,y],[u,v])=>[x-u,y-v],O=([x,y])=>[[x,y],[-y,x],[-x,-y],[y,-x]],abs=x=>x<0n?-x:x,gcd=(a,b)=>{a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a},K=z=>z.join(",");
 const result={configurations:0,mixedPairs:0,localChecks:0,orbitPairs:0,pinnedFourChecks:0,linearPairChecks:0,synthetic:{orbitPairs:0,pins:0,triple:0,radialChecks:0,maxTriple:0}};
 for(const record of [...compact,skew]){
 const ps=record.ps.map(BigInt),gs=record.gs.map(z=>z.map(BigInt)),Q=ps.reduce((a,b)=>a*b,1n);
 for(const cse of record.cases)for(const [field,metric] of [["initial","baseline"],["A","final"]]){
 const A=cse[field].map(c=>c.map(t=>t.map(z=>z.map(BigInt)))),P=A.map(c=>c.flat().flatMap(O)),n=P[0].length;
 if(P[1].length!==n||new Set(P.flat().map(K)).size!==2*n)throw Error("sizes");
 const full=(c,t,i)=>c===0?(i<4?(i>>1)===(t>>1):((i-4)>>1)===(t&1)):(i<4?(i&1)===(t>>1):(i&1)===(t&1));
 for(let c=0;c<2;c++)for(let t=0;t<4;t++)for(const [x,y] of A[c][t]){
 if(4n*(x*x+y*y)>=Q||abs(x+y)%2n!==BigInt(c))throw Error("radius/parity");
 for(let i=0;i<8;i++){const [u,v]=gs[i],p=ps[i],s=(x*u+y*v)%p===0n&&(y*u-x*v)%p===0n,r=(x*u-y*v)%p===0n&&(y*u+x*v)%p===0n;if(s!==full(c,t,i)||r)throw Error("orientation");result.localChecks++}
 }
 const palette=new Set(),pin=P.map(c=>c.map(()=>new Set()));let g=0n;
 for(let i=0;i<n;i++)for(let j=0;j<n;j++){let a=P[0][i],b=P[1][j],k=N(a)+N(b)-2n*D(a,b);if(k<=0n)throw Error("distance");palette.add(k);pin[0][i].add(k);pin[1][j].add(k);g=gcd(g,k);result.mixedPairs++}
 const sizes=pin.flat().map(x=>x.size),def=2*n*n-sizes.reduce((a,b)=>a+b,0),m=cse[metric];if(palette.size!==m.K||g!==BigInt(m.gcd)||def!==(m.pinDeficit??0))throw Error("replay");
 for(let c=0;c<2;c++)for(const a of A[c].flat()){
 const labels=A[1-c].flat().map(b=>new Set(O(b).map(v=>N(a)+N(v)-2n*D(a,v))));
 for(const L of labels){if(L.size!==4)throw Error("four");result.pinnedFourChecks++}
 for(let i=0;i<labels.length;i++)for(let j=0;j<i;j++){let q=0;for(const v of labels[i])if(labels[j].has(v))q++;if(q>1)throw Error("linear");result.orbitPairs++}
 const union=new Set(labels.flatMap(s=>[...s]));if(union.size*(union.size-1)<3*n)throw Error("pair budget");result.linearPairChecks++;
 }
 result.configurations++;
 }
 }
 // Independently solve line intersections with Cramer's rule; no floating point or prior moment code.
 const reps=[];for(let x=1n;x<=5n;x++)for(let y=0n;y<=5n;y++)reps.push([x,y]);
 for(let i=0;i<reps.length;i++)for(let j=0;j<i;j++){
 const b=reps[i],c=reps[j],B=N(b),C=N(c);if(B===C)continue;result.synthetic.orbitPairs++;
 const lines=O(b).flatMap(u=>O(c).map(v=>sub(u,v))),delta=B-C,seen=new Set();let triple=0;
 for(let s=0;s<16;s++)for(let t=0;t<s;t++){
 const [x,y]=lines[s],[u,v]=lines[t];let den=2n*cross(lines[s],lines[t]);if(!den)continue;let X=delta*(v-y),Y=delta*(x-u),g=gcd(gcd(X,Y),den);X/=g;Y/=g;den/=g;if(den<0n){den=-den;X=-X;Y=-Y}
 const key=K([X,Y,den]);if(seen.has(key))continue;seen.add(key);result.synthetic.pins++;
 const aa=[X,Y],A=N(aa),S=new Set(O(b).map(z=>A+den*den*B-2n*den*D(aa,z))),T=new Set(O(c).map(z=>A+den*den*C-2n*den*D(aa,z)));const common=[...S].filter(k=>T.has(k)).length;
 if(common>3)throw Error("4 unequal");if(common===3){triple++;result.synthetic.triple++;const h=4n*A*A-4n*A*den*den*(B+C)+5n*den**4n*(C-B)**2n;if(h!==0n)throw Error("radial");result.synthetic.radialChecks++}
 }
 if(triple>16)throw Error("16");result.synthetic.maxTriple=Math.max(result.synthetic.maxTriple,triple);
 }
 return result;
}
console.log(JSON.stringify(replay(JSON.parse(fs.readFileSync(__dirname+'/correlated-double.json','utf8')),JSON.parse(fs.readFileSync(__dirname+'/skewed-blocks.json','utf8'))),null,2));
