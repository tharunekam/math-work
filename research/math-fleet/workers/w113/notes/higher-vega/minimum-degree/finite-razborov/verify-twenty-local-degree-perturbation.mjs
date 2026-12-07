import {readFileSync} from 'node:fs';
import {gunzipSync} from 'node:zlib';
import './verify-hard-occupancy-duals.mjs';
const read=name=>readFileSync(new URL(name,import.meta.url),'utf8'),data=name=>JSON.parse(read(name));
const raw=JSON.parse(gunzipSync(Buffer.from(read('twenty-gram.json.gz.b64').trim(),'base64')));
function verify(J,raw,receipt,cases,hardCases){
 const ck=(v,s)=>{if(!v)throw Error(s);},H=[417,834,676,360,720],ff=raw.filter(b=>b.name!=='four');
 ck(raw.length===6&&ff.length===5&&new Set(cases.map(r=>r.name)).size===5&&cases.length===5,'wrong branch count');
 ck(receipt.comparisons===8678432&&receipt.non_three_colorable_cap==='1999/100000'&&receipt.results.every(r=>!r.degree_multipliers.length),'wrong source theorem');
 const all=Array.from({length:2048},(_,i)=>i).filter(m=>J.edges.every(([a,b])=>!((m>>a&1)&&(m>>b&1))));
 ck(all.length===103,'incorrect marked graph');const result=[];
 for(const b of ff){
 ck(b.cap[0]===1999&&b.cap[1]===100000&&b.rows.every(r=>r.kind==='half'),'extra degree inequalities in the Gram certificate');
 const r=cases.find(r=>r.name===b.name);ck(r&&r.weights.every(([m,w])=>all.includes(m)&&(!H.includes(m)||b.allowed.includes(m))&&Number.isSafeInteger(w)&&w>0),'bad reserve');
 const mass=f=>r.weights.reduce((s,[m,w])=>s+(f(m)?w:0),0),total=mass(()=>true);
 let lo=Math.min(...J.R.map((_,i)=>mass(m=>m>>i&1))),den=total;
 if(b.needed.length){const a=b.needed.reduce((s,h)=>s+mass(m=>!(m&h)),0),d=b.needed.length*total;
 if(a*den<lo*d){lo=a;den=d;}}
 const gcd=(a,b)=>b?gcd(b,a%b):a,g=gcd(lo,den);lo/=g;den/=g;
 ck((59*lo-20*den)*2773>=4*59*den,'reserve gap too small');
 result.push({name:b.name,degree:[lo,den]});
 }
 const four=hardCases.find(r=>r.name==='four'),five=hardCases.find(r=>r.name==='five');
 ck(four.maximum===22&&four.total===65&&four.deficits.join(',')==='3,3,3,3'&&five.maximum*3===five.total,'invalid excluded populations');
 const N=46999056n,D=138647227n;ck(59n*N*2773n*49999n===20n*D*2773n*49999n-4n*59n*D&&65n*N>22n*D,'wrong global threshold');
 ck(1999n+1n===100000n/50n&&1n+49999n===50000n,'wrong slack');
 return {maximumShortfall:[4,2773*49999],threshold:[Number(N),Number(D)],markedCap:[1999,100000],modulus:'epsilon / (2*(4/2773+epsilon))',reserves:result};
}
const result=verify(data('verified-jin.json').data,raw,data('verified-jin-twenty.json'),data('twenty-local-degree-reserves.json'),data('hard-occupancy-duals.json'));
if(JSON.stringify(result)!==JSON.stringify(data('twenty-local-degree-replay.json')))throw Error('receipt mismatch');
console.log(JSON.stringify(result));
