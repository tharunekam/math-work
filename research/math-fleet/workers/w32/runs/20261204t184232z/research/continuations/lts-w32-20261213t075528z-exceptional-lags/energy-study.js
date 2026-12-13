function energyStudy(){
let cases=[["prior",[[0,0],[-93,10],[-93,-10]]],["triangle",[[0,0],[1,0],[0,1]]]],rows=[],checks=[];
const mod=(x,m)=>(x%m+m)%m;
function root(p,a,b,L){let r=0;while(r<p&&(mod(r*r+1,p)!==0||mod(a-b*r,p)!==0))r++;if(r===p)throw Error("root");let q=p;for(let t=1;t<L;t++){let old=r;for(let j=0;j<p;j++){let v=old+j*q;if(mod(v*v+1,q*p)===0){r=v;break}}q*=p}return r}
const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c],add=([a,b],[c,d])=>[a+c,b+d],norm=([a,b])=>a*a+b*b;
function energyResidues(C,a,b,L){
let p=a*a+b*b,q=p**L,r=root(p,a,b,L),g=mod(a+b*r,q),h=mod(a-b*r,q),powers=[1],hp=[1];
for(let j=1;j<L;j++){powers.push(mod(powers[j-1]*g,q));hp.push(mod(hp[j-1]*h,q))}
let words=[0];for(let j=0;j<L;j++){let slot=C.map(([x,y])=>mod(mod(x+y*r,q)*mod(powers[j]*hp[L-1-j],q),q));words=words.flatMap(x=>slot.map(y=>mod(x+y,q)))}
let hist=new Map();for(let x of words)for(let y of words){let d=mod(x-y,q);hist.set(d,(hist.get(d)||0)+1)}
let E=[...hist.values()].reduce((z,v)=>z+v*v,0);
return {L,q,root:r,words:words.length,occupied:new Set(words).size,differenceResidues:hist.size,E,threshold:Math.log(E)/(3*L*Math.log(C.length))}
}
function coordinates(C,g,k){
let h=[g[0],-g[1]],hp=[[1,0]],gp=[[1,0]];for(let j=1;j<=k;j++){hp.push(mul(hp[j-1],h));gp.push(mul(gp[j-1],g))}
let basis=gp.map((v,j)=>mul(v,hp[k-j])),A=[],B=[];
for(let t=0;t<3**k;t++){let a=[0,0],par=0,u=t;for(let j=0;j<k;j++){let d=u%3;u=Math.floor(u/3);par^=+(d!==0);a=add(a,mul(C[d],basis[j]))}let b=add(a,mul(C[1],basis[k]));A.push(par?b:a);B.push(par?a:b)}return {A,B}
}
for(let [name,C] of cases)for(let [a,b] of [[2,1],[3,2],[4,1]]){
let p=a*a+b*b,byL=[],r0=root(p,a,b,1),c0=mod(C[1][0]+C[1][1]*r0,p),anchorE=c0===0?16:mod(2*c0,p)===0?8:6;for(let L=1;L<=6;L++){let e=energyResidues(C,a,b,L);rows.push({name,p,...e});byL.push(e.E)}
for(let k=1;k<=6;k++){let {A,B}=coordinates(C,[a,b],k),hist=new Map(),labels=new Set();if(new Set(A.concat(B).map(String)).size!==2*A.length)throw Error("distinct");for(let x of A)for(let y of B){let d=[x[0]-y[0],x[1]-y[1]],key=String(d);hist.set(key,(hist.get(key)||0)+1);labels.add(norm(d))}
let E=[...hist.values()].reduce((s,x)=>s+x*x,0),n=A.length,bounds=[];
for(let L=1;L<=k;L++){let m=Math.floor(k/L),rem=k%L;let bound=anchorE*byL[L-1]**m*(rem?byL[rem-1]:1);if(E>bound)throw Error("energy bound");bounds.push({L,bound})}
checks.push({name,p,k,n,K:labels.size,differenceVectors:hist.size,actualVectorEnergy:E,anchorEnergy:anchorE,bestEnergyBound:Math.min(...bounds.map(x=>x.bound)),bounds})}
}
return {residueEnergy:rows,completeChecks:checks}
}
console.log(JSON.stringify(energyStudy(),null,2));
