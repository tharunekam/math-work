// Exact safe-integer actual coordinate experiments. Run: node quotient-disks.js
const assert=(x)=>{if(!x)throw Error("assertion failed")};
const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c];
const norm=([x,y])=>{let v=x*x+y*y;assert(Number.isSafeInteger(v));return v};
const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a};
const key=p=>p.join(",");
const blocks=[[[5,2,1],[13,3,2],[17,4,1]],[[101,10,1],[109,10,3],[113,8,7]]];
const q=blocks.flat().reduce((v,p)=>v*p[0],1);
const words=[0,3,5,6];
const disk=(R,par)=>{const out=[];for(let x=-R;x<=R;x++)for(let y=-R;y<=R;y++)if(x*x+y*y<=R*R&&((x+y)&1)===par)out.push([x,y]);return out};
function generators(mode){
 let G=[];
 if(mode==="even-words")for(const w of words)for(const v of words){
 let z=[1,0];for(let k=0;k<2;k++)for(let j=0;j<3;j++){let [p,x,y]=blocks[k][j];z=mul(z,[x,((k?v:w)>>j)&1?-y:y])}
 assert(norm(z)===q);G.push(z)
 }
 if(mode==="full-types")for(let w=0;w<3;w++)for(let v=0;v<3;v++){
 let z=[1,0],Z=1;for(let k=0;k<2;k++)for(let j=0;j<3;j++){let [p,x,y]=blocks[k][j],i=k?v:w;if(i===j){z=mul(z,[p,0]);Z*=p}else z=mul(z,[x,(j-i+3)%3===1?-y:y])}
 assert(norm(z)===q*Z);G.push(z)
 }
 return G
}
function cloud(G,R,par){let pts=new Map;for(let g of G)for(let u of disk(R,par)){let p=mul(g,u);pts.set(key(p),p)}return [...pts.values()].sort((a,b)=>norm(a)-norm(b)||a[0]-b[0]||a[1]-b[1])}
function actual(mode,R){
 let G=generators(mode),AA=cloud(G,R,0),BB=cloud(G,R,1),n=Math.min(AA.length,BB.length),A=AA.slice(0,n),B=BB.slice(0,n);
 let palette=new Set,ecount=new Map,ordered=0,maxFiber=0,minPin=n,g=0;
 for(let a of A){let row=new Map;for(let b of B){let k=norm([a[0]-b[0],a[1]-b[1]]);assert(k>0&&k%2===1);for(let block of blocks)assert(block.some(([p])=>k%p===0));palette.add(k);g=gcd(g,k);let e=q/gcd(q,k);ecount.set(e,(ecount.get(e)||0)+1);row.set(k,(row.get(k)||0)+1)}
 minPin=Math.min(minPin,row.size);for(let r of row.values()){ordered+=r*(r-1);maxFiber=Math.max(maxFiber,r)}}
 // Reverse pins are counted independently.
 let minPinB=n,maxFiberB=0,orderedB=0;
 for(let b of B){let row=new Map;for(let a of A){let k=norm([a[0]-b[0],a[1]-b[1]]);row.set(k,(row.get(k)||0)+1)}minPinB=Math.min(minPinB,row.size);for(let r of row.values()){orderedB+=r*(r-1);maxFiberB=Math.max(maxFiberB,r)}}
 return {mode,R,types:G.length,untrimmed:[AA.length,BB.length],n,K:palette.size,gcd:g,minPin,maxFiber,ordered,minPinB,maxFiberB,orderedB,eTypes:ecount.size,maxE:Math.max(...ecount.keys()),maxNorm:Math.max(...A.map(norm),...B.map(norm))}
}
function saturation(alpha,beta,R,S){
 const A=norm(alpha),B=norm(beta),L=Math.sqrt(A)*R+Math.sqrt(B)*S-2*Math.sqrt(A*B);
 const P=disk(R,0).map(u=>mul(alpha,u)),Q=disk(S,1).map(v=>mul(beta,v));let diffs=new Set,palette=new Set;
 for(let a of P)for(let b of Q){let z=[a[0]-b[0],a[1]-b[1]];diffs.add(key(z));palette.add(norm(z))}
 let tested=0,labels=new Set;for(let z of disk(Math.ceil(L),1)){if(norm(z)<=L*L-1e-7){assert(diffs.has(key(z)));tested++;labels.add(norm(z))}}
 return {alpha,beta,R,S,A,B,L,points:[P.length,Q.length],pairs:P.length*Q.length,actualDiffs:diffs.size,actualPalette:palette.size,tested,attainedLabels:labels.size}
}
const results=[];for(let m of ["even-words","full-types"])for(let R of [3,5,8])results.push(actual(m,R));
const tests=[saturation([2,1],[2,-1],8,8),saturation([3,2],[3,-2],12,12),saturation(mul([2,1],[3,2]),mul([2,-1],[3,-2]),20,20),saturation([2,1],[3,2],10,11)];
const receipt={q,blocks,results,tests,totalBalancedPairs:results.reduce((v,x)=>v+x.n*x.n,0),totalSaturationPairs:tests.reduce((v,x)=>v+x.pairs,0),totalSaturationVectors:tests.reduce((v,x)=>v+x.tested,0)};
console.log(JSON.stringify(receipt,null,2));
