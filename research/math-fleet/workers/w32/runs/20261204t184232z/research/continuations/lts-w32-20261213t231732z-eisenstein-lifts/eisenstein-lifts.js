function experiment(){
const H=[[0n,0n],[1n,0n],[-1n,0n],[0n,1n],[0n,-1n],[1n,1n],[-1n,-1n]];
const add=([a,b],[c,d])=>[a+c,b+d], sub=([a,b],[c,d])=>[a-c,b-d], mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c-b*d], bar=([a,b])=>[a-b,-b], norm=([a,b])=>a*a-a*b+b*b, key=z=>z.join(","), odd=z=>z%2n!==0n;
const D=[...new Map(H.flatMap(a=>H.map(b=>{let d=sub(a,b);return[key(d),d]}))).values()];
const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a};
function prime(p){if(p<2)return false;for(let d=2;d*d<=p;d++)if(p%d===0)return false;return true}
function rep(p){if(!prime(p)||p%12!==1)throw Error("bad prime "+p);for(let a=1;a<=2*Math.sqrt(p);a++)for(let b=1;b<=2*Math.sqrt(p);b++)if(a*a-a*b+b*b===p)return[BigInt(a),BigInt(b)];throw Error("no rep")}
function rec(letters,b,fn){const word=[];function loop(){if(word.length===b){fn(word);return}for(let x of letters){word.push(x);loop();word.pop()}}loop()}
const formalCache={};
function formal(b){if(formalCache[b])return formalCache[b];const s=new Set(),support={};let words=0;
rec(D,b,w=>{if(!odd(w.reduce((a,z)=>a+z[0],0n)))return;words++;let v=[w.reduce((a,z)=>a+norm(z),0n).toString()];for(let i=0;i<b;i++)for(let j=i+1;j<b;j++)v.push(key(mul(w[i],bar(w[j]))));s.add(v.join(";"));let k=w.filter(z=>norm(z)>0n).length;support[k]=(support[k]||0)+1});
const expected=(19**b-3**b)/8-2*b+2-16*b*(b-1)/2;
if(s.size!==expected)throw Error("formula");
return formalCache[b]={words,formal:s.size,support}}
function run(blocks,signs,mode){
let b=blocks.length,P=1n;
const gs=blocks.map((ps,j)=>ps.reduce((g,p)=>{P*=BigInt(p);return mul(g,signs[j]?bar(rep(p)):rep(p))},[1n,0n]));
const ws=gs.map((g,j)=>gs.reduce((w,h,k)=>k===j?(mode==="equal"?mul(w,bar(h)):w):mul(w,h),[1n,0n]));
const A=[],B=[];let seen=new Set();
rec(H,b,w=>{let z=w.reduce((s,d,j)=>add(s,mul(d,ws[j])),[0n,0n]);if(seen.has(key(z)))throw Error("noninjective");seen.add(key(z));(odd(w.reduce((s,d)=>s+d[0],0n))?B:A).push(z)});
(A.length>B.length?A:B).pop();if(A.length!==B.length)throw Error("balance");
let palette=new Set(),g=0n,ma=Infinity,mb=Infinity,R2=0n;
for(let z of [...A,...B])if(norm(z)>R2)R2=norm(z);
const allB=new Array(B.length).fill(0),pinLabel=mode==="equal"?P:null;
for(let a of A){let count=0;for(let j=0;j<B.length;j++){let L=norm(sub(a,B[j]));palette.add(L.toString());if(L===pinLabel){count++;allB[j]++}}ma=Math.min(ma,count)}
mb=Math.min(...allB);
for(let s of palette)g=gcd(g,BigInt(s));
if(g!==1n)throw Error("nonprimitive");
let words=new Set(),wc=0;
rec(D,b,w=>{if(!odd(w.reduce((s,d)=>s+d[0],0n)))return;wc++;let z=w.reduce((s,d,j)=>add(s,mul(d,ws[j])),[0n,0n]);words.add(norm(z).toString())});
if(words.size!==palette.size||[...words].some(x=>!palette.has(x)))throw Error("palette mismatch");
if(mode==="equal"&&(ma<2*b-1||mb<2*b-1))throw Error("pin certificate");
let active=0;for(let p of blocks.flat()){let q=BigInt(p);if([...palette].some(x=>BigInt(x)%q===0n)&&[...palette].some(x=>BigInt(x)%q!==0n))active++}
if(active!==blocks.flat().length)throw Error("inactive");
return {blocks,signs,mode,n:A.length,P:P.toString(),R2:R2.toString(),subperiod:mode==="equal"?R2<P*P:R2<P,K:palette.size,gcd:g.toString(),minPinAtP:mode==="equal"?[ma,mb]:null,active,words:wc,directEdges:A.length*B.length,formal:mode==="equal"?formal(b).formal:(19**b-3**b)/8}
}
let configs=[[[13],[37]],[[13,37],[1009,1021]],[[13],[37],[61]],[[13,37],[1009],[10009]],[[13],[37],[61],[73]],[[13,37],[61,73],[1009,1021],[10009,10069]]];
let out=[];for(let blocks of configs){for(let mode of ["equal","private"]){let signs=blocks.map((_,i)=>i%2);out.push(run(blocks,signs,mode))}}
return {alphabet:H.map(key),difference:D.map(key),formal:[2,3,4].map(b=>({b,...formal(b)})),cases:out}
}
console.log(JSON.stringify(experiment(),null,2));
