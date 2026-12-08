'use strict';
const {oneFixedWords}=require('./five-circular-eight-three-one-fixed.js'),{twoFixedWords}=require('./five-circular-eight-three-two-fixed.js');
function phaseSystem(kind,id){const B=kind==='two'?twoFixedWords():oneFixedWords(),K=B.K,word=kind==='full'?id:B.records[id].word,z=kind==='full'?B.fromLabels(word):B.systems(word),{one,m,add,sub,mul}=K,zero=new Map(),pa=(...rows)=>{const h=new Map();for(const a of rows)for(const [i,s] of a){const q=add(h.get(i)||zero,s);if(q.size)h.set(i,q);else h.delete(i);}return h;},pp=(v,e=0)=>new Map(v.size?[[e,v]]:[]),ps=(p,v)=>new Map([...p].map(([i,x])=>[i,mul(x,v)]).filter(t=>t[1].size)),pd=(p,q)=>pa(p,ps(q,m(0,0,-1n))),pm=(p,q)=>pa(...[...q].map(([i,v])=>new Map([...ps(p,v)].map(([j,x])=>[i+j,x])))),A=[[1,0],[-1,0],[0,1],[0,-1]],fixed=K.D.map(d=>pp(d)),moving=A.map(([x,y])=>pd(pp(add(one,one)),pa(pp(m(-x,-y),1),pp(m(x,y),-1)))),palette=[...fixed,...moving],guards=[pp(z.den),pd(z.X,z.Y),pd(pm(z.X,z.Y),pp(mul(z.den,z.den))),...palette,...palette.map(h=>pd(h,pp(m(0,0,4n))))];
 for(let i=0;i<8;i++)for(let j=0;j<i;j++)guards.push(pd(palette[i],palette[j]));
 const terms=p=>[...p].flatMap(([r,v])=>[...v].map(([k,c])=>[...K.unpack(k),r,String(c)]));
 return {kind,id,word,line:terms(z.line),norm:terms(z.norm),options:z.options.map(terms),guards:guards.map(terms)};}
module.exports={phaseSystem};
if(require.main===module)console.log(JSON.stringify(phaseSystem(process.argv[2],process.argv[2]==='full'?process.argv[3].split(',').map(Number):Number(process.argv[3]))));
