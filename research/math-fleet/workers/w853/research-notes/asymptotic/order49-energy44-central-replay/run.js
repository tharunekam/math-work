'use strict';
const fs=require('node:fs'),path=require('node:path'),impl=path.join(__dirname,'implementation');
const read=(dir,file)=>fs.readFileSync(path.join(dir,file),'utf8'),json=(dir,file)=>JSON.parse(read(dir,file));
const eq=(a,b,name)=>{if(JSON.stringify(a)!==JSON.stringify(b))throw Error(name);};
const eng=path.join(impl,'graph-engine'),inputs=path.join(eng,'engine','kernel','inputs'),L=44;
const requested=process.argv[2]===undefined?[8,9,10]:[Number(process.argv[2])];
if(requested.some(x=>![8,9,10].includes(x)))throw Error('use cell 8, 9 or 10');
require(path.join(inputs,'verify-inputs.js')).verify(k=>read(inputs,k));
const M=require(path.join(eng,'stream.js')).factory(k=>read(path.join(eng,'engine'),k),L),scalar=M.scalar();
eq(scalar,json(__dirname,'scalar.json'),'original scalar and original tests');
const bank=path.join(eng,'bank'),planes=M.standard(),seeds=M.seedList();eq(planes,json(bank,'baseline/initial.json'),'original supports');eq(seeds,json(bank,'baseline/centres.json'),'original reference centers');
for(let i=0;i<seeds.length;i+=8){const extra=M.seeds(i,i+8);eq(extra,json(bank,'part-'+i+'/planes-'+i+'.json'),'original extra supports '+i);planes.push(...extra);}
if(planes.length!==124)throw Error('support count');
const solve=require(path.join(impl,'solver.js')).solveWords;
for(const cell of requested){const dir=path.join(__dirname,'cells',String(cell)),inv=json(dir,'inventory.json');
 if(!inv.full||inv.n!==49||inv.L!==44||inv.cell!==cell)throw Error('invalid inventory');
 eq(inv.interval,scalar.cuts[cell],'price interval');
 let at=0,words=[],first=0,second=0,least=Infinity;
 function consume(){if(!words.length)return;const off=at-words.length;
   eq(words,json(dir,'words-'+off+'.json'),'sparse permutations '+off);
   const p=solve(k=>read(impl,k),44,words,json(dir,'checked-'+off+'.json'));
   if(p.remaining.length||p.verified!==words.length)throw Error('unsettled terminal group');
   first+=p.stage1Passed;second+=p.stage2Passed;
   for(const [r,count] of p.stage1)if(r[4]&&count)least=Math.min(least,r[2]);
   for(const z of p.stage2)if(z.words.length&&z.row[4])least=Math.min(least,z.row[2]);words=[];
 }
 const stats=M.search({...scalar,cuts:[scalar.cuts[cell]]},planes,(_f,w,rank)=>{if(rank!==at)throw Error('graph rank');words.push(w);at++;if(words.length===1000)consume();});
 consume();eq(stats,inv.graph,'original full graph');
 if(at!==inv.knownWords||first+second!==at)throw Error('inventory size');
 console.log(JSON.stringify({n:49,L,cell,interval:scalar.cuts[cell].slice(0,2),words:at,first,second,leastPassingTenMillionths:least,states:stats.stats.reduce((sum,v)=>sum+v.visits,0)}));
}
