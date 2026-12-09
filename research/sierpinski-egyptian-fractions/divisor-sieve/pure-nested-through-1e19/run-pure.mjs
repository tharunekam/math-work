import fs from 'node:fs';
import crypto from 'node:crypto';
import {execFileSync} from 'node:child_process';
import {canonicalSurvivors} from './interval-func.mjs';
import {nestedCatalogue,testCatalogue} from './catalogue.mjs';

const parent=fs.readFileSync('canonical.lean','utf8');
const catalogue=nestedCatalogue(250,parent);
const unit=10n**17n;
const start=Number(process.argv[2] || 10),stop=Number(process.argv[3] || 100);
function direct(k,s,d) {
 const p=278460n*BigInt(k)+1n;
 const ss=BigInt(s),dd=BigInt(d);
 if(s<1 || d<1 || (ss*p+1n)%dd !== 0n || (dd+1n)%(5n*ss) !== 0n)throw Error('false witness '+[k,s,d]);
}
fs.mkdirSync('pure-output',{recursive:true});
for(let i=start;i<stop;i++){
 const outfile='pure-output/shard-'+i+'.json';
 if(fs.existsSync(outfile))continue;
 const stem='pure-output/wide-'+i;
 const {indices}=canonicalSurvivors(parent,unit*BigInt(i+1),unit*BigInt(i));
 const found=new Map();
 const residual=[];
 for(const k of indices) {
   const w=testCatalogue(k,catalogue);
   if(w)found.set(k,[w[1],w[2]]);
   else residual.push(k);
 }
 fs.writeFileSync(stem+'.txt',residual.join('\n')+'\n');
 execFileSync('./wide-search',[stem+'.txt',stem+'-out.txt']);
 for(const line of fs.readFileSync(stem+'-out.txt','utf8').trim().split('\n').filter(Boolean)) {
   const [k,s,d]=line.split(' ').map(Number);if(s)found.set(k,[s,d]);
 }
 const missing=[];const hash=crypto.createHash('sha256');
 let maxS=0,maxD=0;
 for(const k of indices){
  const w=found.get(k);
  if(!w){missing.push(k);continue;}
  const [s,d]=w;direct(k,s,d);maxS=Math.max(s,maxS);maxD=Math.max(d,maxD);
  hash.update(k+' '+s+' '+d+'\n');
 }
 const result={shard:i,lowerExclusive:String(BigInt(i)*unit),upperInclusive:String(BigInt(i+1)*unit),candidates:indices.length,fast:indices.length-residual.length,wide:found.size-(indices.length-residual.length),maxS,maxD,missing,sha256:hash.digest('hex')};
 fs.writeFileSync(outfile,JSON.stringify(result)+'\n');
 console.log(i,result.candidates,residual.length,missing.length,result.sha256);
}
