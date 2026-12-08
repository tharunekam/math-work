'use strict';
const {pg,modp}=require('./six-higher-eight-pin-curve-sieve.js');
const {primitiveMat,primitiveZ,divZ,prodZ,diffZ,gcdZ}=require('./six-higher-model-nine-projection.js');
const {gcdV}=require('./six-higher-model-one-reflected-spokes.js');
const {allResZ,physicalCosine}=require('./six-higher-model-one-step-projection.js');
const prime=65521,trim=p=>{while(p.length&&!p.at(-1))p.pop();return p;};
function divRows(A,B){if(!B.length)throw Error('empty bivariate divisor');let P=A.map(p=>p.slice());const q=Array.from({length:Math.max(0,1+A.length-B.length)},()=>[]);while(P.length>=B.length){const i=P.length-B.length,c=divZ(P.at(-1),B.at(-1));if(c===null)return null;q[i]=c;for(let j=0;j<B.length;j++)P[i+j]=diffZ(P[i+j],prodZ(c,B[j]));while(P.length&&!P.at(-1).length)P.pop();}return P.length?null:q;}
function onlyNondegenerate(r,excluded){const evalAt=p=>trim(p.map(row=>{let z=0;for(let i=row.length-1;i>=0;i--)z=modp(37*z+Number(row[i]%BigInt(prime)));return z;}));let reduced=evalAt(r);for(const b of excluded){if(!b.length)return [];for(;;){if(r.length<=1)return r;const bm=evalAt(b);if((reduced.length===r.length||bm.length===b.length)&&pg(reduced,bm).length===1)break;const g=gcdV(r,b);if(g.length<2)break;if(divRows(b,g)===null)throw Error('bad forbidden divisor');const q=divRows(r,g);if(!q)throw Error('bad seed divisor');r=q;reduced=evalAt(r);}}return r;}
function commonProjection(seed,opts,forbiddenOrders=[1,2,3,4],allowWild=false,toSupport=physicalCosine){const out=new Map();let wild=false;function add(p){const q=toSupport(p,forbiddenOrders);if(q.length>1)out.set(q.join(),q.map(String));}
 let content=primitiveMat(seed);add(content.content);const input=content.rows;
 function recur(g){if(g.length===1){add(g[0]);return;}const mats=opts.map(group=>group.map(q=>allResZ(g,q)));const good=mats.filter(q=>q.every(p=>p.length));
 if(good.length){good.sort((a,b)=>a.reduce((n,q)=>n+q.length,0)-b.reduce((n,q)=>n+q.length,0));const mods=good.map(v=>v.map(p=>trim(p.map(t=>modp(Number(t%BigInt(prime)))))));
 for(let p of good[0]){p=primitiveZ(p);for(let j=1;j<good.length&&p.length>1;j++){const red=trim(p.map(t=>modp(Number(t%BigInt(prime)))));let L=[1n];for(let k=0;k<good[j].length;k++){if(red.length===p.length&&pg(red,mods[j][k]).length===1)continue;const d=gcdZ(p,good[j][k]);if(d.length>1)L=primitiveZ(prodZ(divZ(L,gcdZ(L,d)),d));if(L.length===p.length)break;}p=L;}add(p);}return;}
 for(let j=0;j<opts.length;j++)for(let k=0;k<opts[j].length;k++)if(!mats[j][k].length&&opts[j][k].length){const d=gcdV(g,opts[j][k]);if(d.length>1&&d.length<g.length){const h=divRows(g,d);if(!h)throw Error('seed split failed');recur(h);recur(d);return;}}
 if(allowWild){wild=true;return;}throw Error('unresolved common observer curve');}
 recur(input);return wild?null:[...out.values()];}
function projectionThree(Kernel,record){const {K,build}=Kernel,z=build(record),ex=[];if(!z.off.size||!z.central.size)return {word:record,cosinePolynomials:[],geometricExclusion:true};for(const h of K.D)ex.push(K.rect(h));for(let i=0;i<K.D.length;i++)for(let j=0;j<i;j++)ex.push(K.rect(K.sub(K.D[i],K.D[j])));
 const r=onlyNondegenerate(K.rect(z.r),[...ex,K.rect(z.off),K.rect(z.central)]);if(!r.length)return {word:record,cosinePolynomials:[]};return {word:record,cosinePolynomials:commonProjection(r,z.options.map(g=>g.map(t=>K.rect(t))))};}

module.exports={projectionThree,divRows,onlyNondegenerate,commonProjection};
if(require.main===module){const {modelThreeRecords}=require('./six-higher-model-three-observers.js'),{modelZeroPencil}=require('./high-model-zero/pencil.js'),bank=modelThreeRecords(modelZeroPencil),i=Number(process.argv[2]);console.log(JSON.stringify(projectionThree(bank,bank.records[i].word)));}
