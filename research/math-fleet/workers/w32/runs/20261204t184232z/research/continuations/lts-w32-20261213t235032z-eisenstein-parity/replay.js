function replay(input){
const H=[[0n,0n],[2n,0n],[-2n,0n],[-1n,1n],[1n,-1n],[1n,1n],[-1n,-1n]];
const key=z=>z.join(":"),add=([x,y],[u,v])=>[x+u,y+v],sub=([x,y],[u,v])=>[x-u,y-v],mul=([x,y],[u,v])=>[(x*u-3n*y*v)/2n,(x*v+y*u)/2n],con=([x,y])=>[x,-y],N=([x,y])=>(x*x+3n*y*y)/4n,res=([u,v])=>Number(((u+v)/2n)&1n)+2*Number(v&1n);
const D=[...new Map(H.flatMap(a=>H.map(b=>sub(a,b))).map(z=>[key(z),z])).values()];
function prime(p){let opts=[];for(let v=1;v*v*3<=4*p;v++){let u=Math.floor(Math.sqrt(4*p-3*v*v));if(u*u+3*v*v!==4*p)continue;for(let s of [...new Set([u,-u])]){let a=(s+v)/2;if(Number.isInteger(a)&&a>0)opts.push([a,v,s])}}opts.sort((x,y)=>x[0]-y[0]||x[1]-y[1]);if(!opts.length)throw Error("root");return [BigInt(opts[0][2]),BigInt(opts[0][1])]}
function ws(ps,s){const g=ps.map((p,j)=>s>>j&1?con(prime(p)):prime(p));return g.map((h,j)=>g.reduce((z,t,i)=>mul(z,i===j?con(t):t),[2n,0n]));}
function parity(v){let x=0;while(v){x^=1;v&=v-1}return x}
function addBasis(B,v){for(let i=B.length-1;i>=0;i--)if(v>>i&1){if(B[i])v^=B[i];else{B[i]=v;return}}}
function words(w,alphabet,offset){let a=[[[0n,0n],0]];for(let j=0;j<w.length;j++)a=a.flatMap(([z,v])=>alphabet.map(d=>[add(z,mul(w[j],d)),v|(res(d)<<(2*(offset+j)))]));return a}
function hash(S){let h=14695981039346656037n;for(let L of [...S].sort((a,b)=>a<b?-1:a>b?1:0))for(let ch of L.toString()+"\n")h=BigInt.asUintN(64,(h^BigInt(ch.charCodeAt(0)))*1099511628211n);return h.toString(16).padStart(16,"0")}
let out=[],totalWords=0,directEdges=0,rankTotals={};const directLarge=new Set();
for(let pred of [c=>!c.outer&&c.b===4,c=>!!c.outer,c=>!!c.outer&&c.outer[0]>1000,c=>!!c.outer&&c.best<c.physical]){let z=input.cases.filter(pred).sort((a,b)=>a.best-b.best)[0];if(z)directLarge.add(z)}
for(let c of input.cases){let w=ws(c.ps,c.signs);if(c.outer)w=ws(c.outer,c.outerSigns).flatMap(z=>w.map(t=>mul(z,t)));
let b=w.length,k=Math.floor(b/2),C=w.map(([u,v])=>[((u+v)/2n).toString(),v.toString()].join(","));if(C.join("|")!==c.weights.join("|"))throw Error("weights mismatch");
let left=words(w.slice(0,k),D,0),right=words(w.slice(k),D,k),basis=new Map();for(let [x,u] of left)for(let [y,v] of right){let t=u|v;if(!t)continue;let L=N(add(x,y)),B=basis.get(L);if(!B){B=Array(2*b).fill(0);basis.set(L,B)}addBasis(B,t)}
totalWords+=left.length*right.length;
let masks=[1];for(let j=1;j<b;j++)masks=masks.flatMap(t=>[1,2,3].map(a=>t|(a<<(2*j))));
let counts=masks.map(()=>0),ranks={};for(let B of basis.values()){let rank=B.filter(Boolean).length;if(rank%2)throw Error("non-F4 rank");ranks[rank/2]=(ranks[rank/2]||0)+1;for(let i=0;i<masks.length;i++)if(B.some(v=>parity(v&masks[i])))counts[i]++}
if(counts.join()!==c.counts.join())throw Error("parity census mismatch");
let best=masks[counts.indexOf(c.best)],S=new Set([...basis].filter(([L,B])=>B.some(v=>parity(v&best))).map(([L,B])=>L));if(hash(S)!==c.labelFNV64)throw Error("label hash");
for(let [r,n] of Object.entries(ranks))rankTotals[r]=(rankTotals[r]||0)+n;
let direct=null;if(b<=3||directLarge.has(c)){
let P=words(w,H,0),A=P.filter(([z,v])=>parity(v&best)===0).map(t=>t[0]),B=P.filter(([z,v])=>parity(v&best)===1).map(t=>t[0]);(A.length>B.length?A:B).pop();if(A.length!==c.n||B.length!==c.n||new Set([...A,...B].map(key)).size!==2*c.n)throw Error("points");
let T=new Set(),a=A.map(()=>0),bb=B.map(()=>0),common=BigInt(c.common);for(let i=0;i<A.length;i++)for(let j=0;j<B.length;j++){let L=N(sub(A[i],B[j]));T.add(L);if(L===common){a[i]++;bb[j]++}}
if(T.size!==S.size||[...T].some(L=>!S.has(L)))throw Error("direct set");let hits=[Math.min(...a),Math.min(...bb)];if(Math.min(...hits)<2*b-1)throw Error("pin multiplicity");directEdges+=A.length*B.length;direct={edges:A.length*B.length,minPinAtCommon:hits,hash:hash(T)}}
out.push({ps:c.ps,signs:c.signs,outer:c.outer,outerSigns:c.outerSigns,b:c.b,n:c.n,best:c.best,ranks,direct});
}
return {cases:out,totalWords,directEdges,rankTotals,checkedColorings:input.cases.reduce((a,c)=>a+c.counts.length,0),directCases:out.filter(c=>c.direct).length};
}
const fs=require('node:fs'); console.log(JSON.stringify(replay(JSON.parse(fs.readFileSync(require('node:path').join(__dirname,'sweep.json'),'utf8'))),null,2));
