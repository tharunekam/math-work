import fs from 'node:fs';
import path from 'node:path';
import {fileURLToPath,pathToFileURL} from 'node:url';
import {createRequire} from 'node:module';
import cp from 'node:child_process';
import os from 'node:os';
const require=createRequire(import.meta.url);
const dir=process.env.W248_PACKET_DIR||path.dirname(fileURLToPath(import.meta.url));
const src=process.env.W248_SOURCE_DIR||dir;
const {integralSignedWordCounts:word}=await import(pathToFileURL(path.resolve(src,'../../geometry/signed-integral-word-counts.mjs')).href);
const {smallK}=require(path.join(src,'verify-principal-and-cusp-through-50.cjs'));
const {check,frame}=require(path.join(src,'euclidean-translation-certificates.cjs'));
const {readCirclePacket}=require(path.join(dir,'read-mixed-circle-census.cjs'));
const {circleGuarantee,monotoneFrame}=require(path.join(dir,'mixed-terminal-circle-guarantees.cjs'));
const read=f=>JSON.parse(fs.readFileSync(path.join(dir,f),'utf8'));
const demand=(ok,s)=>{if(!ok)throw Error(s);},same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const official=require(path.join(src,'all-signed-principal-systoles-through-58.json')).classes;
const main=read('upper-all-principal-through-62.json'),odd=read('upper-principal-through-62.json');
const controls=[read('upper-principal-control-56.json'),read('upper-principal-control-58.json')];
function packet(p,step,binary){
 demand(p.levels===1+(p.last-p.first)/step,'level count');
 const det=m=>m[0]*m[3]-m[1]*m[2];let prev=0;
 for(const [n,len,w]of p.principal){
  const x=w.slice(0,4),y=w.slice(4,8),[s,h,k]=w.slice(8);
  demand(n>prev&&n>=p.first&&n<=p.last&&(n-p.first)%step===0,'modulus coverage');prev=n;
  demand(Math.abs(s)===1&&det(x)===1&&det(y)===1&&x.some((a,i)=>a!==s*y[i])&&x.every((a,i)=>(a-s*y[i])%n===0),'original integral principal witness');
  demand(word(x).projectiveHeight===h&&word(y).projectiveHeight===k&&h+k===len,'integral witness cost');
 }
 if(binary){
  const tmp=fs.mkdtempSync(path.join(os.tmpdir(),'modular-principal-'));
  try{const levels=path.join(tmp,'levels'),out=path.join(tmp,'result.json');
   fs.writeFileSync(levels,Array.from({length:p.levels},(_,i)=>p.first+step*i).join('\n')+'\n');
   cp.execFileSync(binary,[String(p.K),levels,out],{stdio:['ignore','ignore','inherit']});
   demand(same(JSON.parse(fs.readFileSync(out)),p),'physical principal replay');
  }finally{fs.rmSync(tmp,{recursive:true,force:true});}
 }
}
for(const p of controls){
 packet(p,2,process.argv[2]);const expected=official.filter(z=>z.n>=p.first&&z.n<=p.last&&z.n%2===1&&z.length<=2*p.K).map(z=>[z.n,z.length]);
 demand(same(expected,p.principal.map(([n,l])=>[n,l])),'independent based signed principal classification');
}
packet(main,1,process.argv[2]);packet(odd,2,process.argv[2]);
demand(main.K===31&&main.first===7002&&main.last===2*main.height&&main.height===9403&&main.halfBall===18454924&&main.rows===4356618,'complete upper range');
demand(same(main.principal.filter(([n])=>n%2),odd.principal)&&same(odd.principal.map(([n,l])=>[n,l]),[[7025,60],[7385,60],[7395,60]]),'odd classifications');
const {levels}=readCirclePacket('upper59',dir),frames=read('odd-gap59-upper-euclidean-frames.json');
const exceptions=[];
for(const [n]of odd.principal){const [_,b,z,x,e,h,s,t]=frames.find(v=>v[0]===n),f=frame(n,z,x),res=(f.b%n+n)%n;
 demand(e===Math.min(res,n-res)&&s===(e===res?1:-1)&&h===f.cost&&h<=e&&b===Math.ceil((e+h)/2)&&h+Math.abs(t)<=b,'upper mixed cutoff');
 check(n,s*b,z,x,t,h+Math.abs(t));const r=levels.get(n),limit=Math.min(b,monotoneFrame(r)),possible=[];
 for(let k=0;k<limit;k++){
  if(smallK(n,k).diameterTooLarge)continue;
  const g=circleGuarantee(n,k,r,60);
  if(Number.isFinite(g.bound))possible.push([k,g.bound]);
 }
 exceptions.push([n,possible]);
}
demand(same(exceptions,[[7025,[]],[7385,[[59,17696],[60,2742]]],[7395,[[60,2469]]]]),'terminal comparison at principal exceptions');
console.log(JSON.stringify({maximumPossibleLevel:2*main.height,range:main.levels,classes:main.principal.map(v=>v.slice(0,2)),comparedControls:controls.map(p=>[p.K,p.levels,p.principal.length]),oddMixed:exceptions,upperConditionalLimit:2469,universalConditionalLimit:524,cycleSites:Math.ceil(3*63/2),purePlusCusps:2*Math.ceil(3*63/2)+12}));
