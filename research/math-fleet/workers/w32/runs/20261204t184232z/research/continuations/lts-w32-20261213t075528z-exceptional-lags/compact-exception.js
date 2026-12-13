function experiment(){
const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c],add=([a,b],[c,d])=>[a+c,b+d],sub=([a,b],[c,d])=>[a-c,b-d],conj=([a,b])=>[a,-b],norm=([a,b])=>a*a+b*b;
const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a<0n?-a:a};
const P0=[[2n,1n],[3n,2n],[4n,1n]],G=[[4n,1n],[6n,1n],[10n,1n],[14n,1n],[20n,1n],[24n,1n]].reduce(mul,[1n,0n]);
const masks=[{name:"prior",C:[[0n,0n],[-93n,10n],[-93n,-10n]]},{name:"triangle",C:[[0n,0n],[1n,0n],[0n,1n]]}];
function build(C,g,k){let h=conj(g),powers=[[1n,0n]],hp=[[1n,0n]];for(let j=1;j<=k;j++){powers.push(mul(powers[j-1],g));hp.push(mul(hp[j-1],h))}
let slot=powers.map((v,j)=>C.map(c=>mul(c,mul(v,hp[k-j])))),A=[],B=[],guar=[];
for(let t=0;t<3**k;t++){let x=[0n,0n],v=t,occ=0;for(let j=0;j<k;j++){let u=v%3;v=Math.floor(v/3);occ+=+(u!==0);x=add(x,slot[j][u])}let y=add(x,slot[k][1]);A.push(occ%2?y:x);B.push(occ%2?x:y);guar.push(2*k+1-occ)}
return {A,B,guar,P:norm(g),R2:A.concat(B).map(norm).reduce((a,b)=>a>b?a:b),W:norm(slot[k][1]),distinct:new Set(A.concat(B).map(String)).size}}
function residue(C,g,L){let D=[...new Map(C.flatMap(a=>C.map(b=>{let d=sub(a,b);return [String(d),d]}))).values()],h=conj(g),gp=[1n,0n],hp=[1n,0n],S=[[0n,0n]];for(let l=0;l<L;l++){S=S.flatMap(x=>D.map(y=>add(mul(h,x),mul(gp,y))));gp=mul(gp,g);hp=mul(hp,h)}
let q=norm(hp);let f=([x,y])=>String(((hp[1]*x-hp[0]*y)%q+q)%q);return {L,residues:[...new Set(S.map(f))].sort((a,b)=>Number(BigInt(a)-BigInt(b))),words:S.length,distinct:new Set(S.map(String)).size}}
function count(C,g,k,control){let a=build(C,g,k),n=a.A.length;if(a.distinct!==2*n)return {k,P:String(a.P),n,distinct:a.distinct,valid:false};if(control.distinct!==2*n)throw Error("control");
let f2a=new Map(),a2f=new Map(),globalWitness=null,pinWitness=null,gg=0n,rowsDef=0,colsDef=0,extraRows=0,extraCols=0,maxDef=0,maxFiberA=0,maxFiberB=0,minDesignated=1e9,cols=Array.from({length:n},()=>new Map()),colsFormal=Array.from({length:n},()=>new Set());
for(let i=0;i<n;i++){let row=new Map(),rf=new Map(),w=0;for(let j=0;j<n;j++){let L=norm(sub(a.A[i],a.B[j])),F=norm(sub(control.A[i],control.B[j]));if(L===0n)throw Error("zero");
if(f2a.has(F)&&f2a.get(F)!==L)throw Error("bad control");f2a.set(F,L);
if(a2f.has(L)&&a2f.get(L)!==F){if(!globalWitness)globalWitness={i,j,L:String(L),F:String(F),priorF:String(a2f.get(L))}}else a2f.set(L,F);
if(row.has(L)&&rf.get(L)!==F&&!pinWitness)pinWitness={color:"A",i,j,L:String(L),F:String(F),priorF:String(rf.get(L))};
if(!rf.has(L))rf.set(L,F);row.set(L,(row.get(L)||0)+1);cols[j].set(L,(cols[j].get(L)||0)+1);colsFormal[j].add(F);if(L===a.W)w++;gg=gcd(gg,L)
}
let cf=new Set();for(let j=0;j<n;j++)cf.add(norm(sub(control.A[i],control.B[j])));let d=cf.size-row.size;rowsDef+=d;extraRows+=+(d>0);maxDef=Math.max(maxDef,d);maxFiberA=Math.max(maxFiberA,...row.values());if(w<a.guar[i])throw Error("guarantee A");minDesignated=Math.min(minDesignated,w)}
for(let j=0;j<n;j++){let d=colsFormal[j].size-cols[j].size;colsDef+=d;extraCols+=+(d>0);maxDef=Math.max(maxDef,d);maxFiberB=Math.max(maxFiberB,...cols[j].values());let w=cols[j].get(a.W)||0;if(w<a.guar[j])throw Error("guarantee B");minDesignated=Math.min(minDesignated,w)}
return {k,P:String(a.P),n,valid:true,edges:n*n,K:a2f.size,formalK:f2a.size,globalDeficit:f2a.size-a2f.size,rowsDef,colsDef,extraRows,extraCols,maxDef,maxFiberA,maxFiberB,minDesignated,gcd:String(gg),subperiod:a.R2<a.P**BigInt(2*k),globalWitness,pinWitness}}
let results=[],residues=[];
for(let {name,C} of masks){for(let g of P0)for(let L of [1,2])residues.push({name,P:String(norm(g)),...residue(C,g,L)});
for(let k=1;k<=6;k++){let ctrl=build(C,G,k);for(let g of P0)results.push({name,...count(C,g,k,ctrl)})}}
return {results,residues,controlP:String(norm(G))}
}
console.log(JSON.stringify(experiment(),null,2));
