function replayTransport(P0,seed){
const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c],norm=([a,b])=>a*a+b*b,gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a},bc=x=>{let n=0;for(;x;x&=x-1)n++;return n},factor=p=>{for(let a=1;a*a<p;a+=2){let b=Math.sqrt(p-a*a);if(Number.isInteger(b)&&b%2===0)return[BigInt(a),BigInt(b)]}throw Error("factor")};
const R0=[...[1,2,3,4].map(()=>[1,2]),...[1,2,3,4].map(()=>[1,3]),null];const TA=[...new Set(seed.flatMap(v=>v.map(e=>e[0][0])))],TB=[...new Set(seed.flatMap(v=>v.map(e=>e[1][0])))];
function evaluate(ext){
let P=[...P0,...(ext?[1201,1213,1217,10009,10037,10061]:[])],F=P.map(factor),rows=[...R0,...(ext?[[1,2],[1,3]]:[])],Q=P.reduce((v,p)=>v*BigInt(p),1n),M=ext?4:1;
function state(t,a,c,k){let row=Math.floor(k/3),j=k%3+1,R=rows[row],bit=row<8?(t>>row)&1:(c>>(row-9))&1;if(R&&R[bit]===j)return[1,1];return bc(a&j)%2?[0,1]:[1,0]}
function point(t,a,c){let z=[1n,0n];for(let k=0;k<P.length;k++){let [u,v]=state(t,a,c,k),[x,y]=F[k];if(u)z=mul(z,[x,y]);if(v)z=mul(z,[x,-y])}return z}
const A=TA.flatMap(t=>Array.from({length:4},(_,a)=>Array.from({length:M},(_,c)=>point(t,a,c))).flat()),B=TB.flatMap(t=>Array.from({length:4},(_,a)=>Array.from({length:M},(_,c)=>point(t,a,c))).flat());
let n=A.length,AX=A.map(z=>[(z[0]-1n)/2n,z[1]/2n]),BX=B.map(z=>[(-z[0]-1n)/2n,-z[1]/2n]);if(new Set([...AX,...BX].map(z=>z.join(","))).size!==2*n)throw Error("disjoint");
let K=new Set(),G=0n,support=new Set();for(const z of A)for(const w of B){let d=norm([z[0]+w[0],z[1]+w[1]])/4n;if(d<=0n)throw Error("positive");K.add(d);G=gcd(G,d);support.add(gcd(Q,d))}
let T=new Set(),NA=AX.map(norm),NB=BX.map(norm);for(let i=0;i<n;i++)for(let j=0;j<n;j++){let d=NA[i]+NB[j]-2n*(AX[i][0]*BX[j][0]+AX[i][1]*BX[j][1]);if(!K.has(d))throw Error("replay");T.add(d)}if(T.size!==K.size)throw Error("replay size");
let witness=new Set(),factors=[];for(const v of seed)for(let c=0;c<M;c++){let ds=v.map(([[t,a],[u,b]])=>{let z=[1n,0n],w=[1n,0n],g=1n;for(let k=0;k<P.length;k++){let e=state(t,a,c,k),f=state(u,b,c,k),[x,y]=F[k],i=Math.min(e[0],f[0]),j=Math.min(e[1],f[1]);g*=BigInt(P[k])**BigInt(i+j);if(e[0]>i)z=mul(z,[x,y]);if(e[1]>j)z=mul(z,[x,-y]);if(f[0]>i)w=mul(w,[x,y]);if(f[1]>j)w=mul(w,[x,-y])}let R=norm([z[0]+w[0],z[1]+w[1]]),d=g*R/4n;return{d,g,R,z,w}});if(ds[0].d!==ds[1].d||!K.has(ds[0].d)||witness.has(ds[0].d))throw Error("witness");witness.add(ds[0].d);if(!factors.length)factors=ds.map(x=>({d:x.d.toString(),g:x.g.toString(),R:x.R.toString(),z:x.z.map(String),w:x.w.map(String)}))}
let radius=0n;for(let z of [...A,...B])if(norm(z)>radius)radius=norm(z);
if(K.size>n*n-witness.size||radius>=Q**4n)throw Error("bound");
return{ext,n,K:K.size,actualSupports:support.size,gcd:G.toString(),targetGcd:gcd(Q,G).toString(),radius2:radius.toString(),witnessLabels:witness.size,witnessEdges:2*witness.size,completeEdges:n*n,replayEdges:n*n,firstFactorization:factors}
}
return [evaluate(false),evaluate(true)]
}
console.log(JSON.stringify(replayTransport([5,13,17,29,37,41,53,61,73,89,97,101,109,1009,1013,1021,1033,1049,1061,1069,1093,1097,1109,1117,1129,1153,1181],[[[[5,0],[20,0]],[[6,2],[23,2]]],[[[9,0],[24,0]],[[10,2],[27,2]]],[[[48,0],[33,0]],[[51,2],[34,2]]],[[[60,0],[45,0]],[[63,2],[46,2]]],[[[80,0],[65,0]],[[83,2],[66,2]]],[[[92,0],[77,0]],[[95,2],[78,2]]],[[[101,0],[116,0]],[[102,2],[119,2]]],[[[105,0],[120,0]],[[106,2],[123,2]]],[[[144,0],[129,0]],[[147,2],[130,2]]],[[[156,0],[141,0]],[[159,2],[142,2]]],[[[165,0],[180,0]],[[166,2],[183,2]]],[[[169,0],[184,0]],[[170,2],[187,2]]],[[[197,0],[212,0]],[[198,2],[215,2]]],[[[201,0],[216,0]],[[202,2],[219,2]]],[[[240,0],[225,0]],[[243,2],[226,2]]],[[[252,0],[237,0]],[[255,2],[238,2]]]]),null,2));
