'use strict';
const swaps=[[],[1,2],[1,3],[1,4],[1,5],[2,3],[2,4],[2,5],[3,4],[3,5]];
function setup(port,fast,original,four,gibbs){const z=original,raw=fast.apply(z.raw,four),data=JSON.parse(JSON.stringify(z.p));const open=L=>port.instantiate(z.b,raw,data,L);let bank;function supports(){if(!bank)bank=open(16).standard(swaps).concat([gibbs]);return bank;}return {open,supports};}
function scalar(g){return g.scalar();}
function run(g,s,bank,limit){if(!s.local.failures.length||s.cuts.every(r=>r[6]))return {n:46,L:s.L,covered:true,primitive:s.local.failures.length===0,terminal:0,minimum:null,steps:[],counts:[],words:[]};const inv=g.search(s,bank,limit),c=g.close(inv.words);const words=inv.words.map(f=>f.flatMap((v,i)=>v===i?[]:[[i,v]]));if(c.covered&&(c.leaves!==words.length||c.planes.reduce((v,row)=>v+row[2],0)!==words.length||words.length&&256n*46n*46n*BigInt(c.minimum)<=1000000000n*BigInt(s.L)))throw Error('terminal coverage');return {n:46,L:s.L,covered:c.covered,primitive:false,terminal:words.length,minimum:c.minimum,steps:c.planes,unresolved:c.unresolved||0,counts:inv.stats,words};}
module.exports={setup,scalar,run};
