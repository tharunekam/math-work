import {readFileSync} from 'node:fs';
import {execFileSync} from 'node:child_process';
import {fileURLToPath} from 'node:url';

function nonadjacent(K,L,gap,base,translation,first,second,horizontal,powerFactor=1n){
  const required=(ok,msg)=>{if(!ok)throw Error(msg);};
  function mod(x,m){return (x%m+m)%m;}
  function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
  function power(x,e,m){let r=1n;for(x=mod(x,m);e;e/=2n){if(e%2n)r=r*x%m;x=x*x%m;}return r;}
  function lcm(a,b){return a/gcd(a,b)*b;}
  function shift(x,p,degree){
    const g=gcd(p,degree);
    required(x%g===0n,"position is incompatible with the prescribed power");
    let a=degree/g,b=p/g,u=1n,v=0n;
    while(b){const q=a/b;[a,b]=[b,a%b];[u,v]=[v,u-q*v];}
    required(a===1n,"missing shift inverse");
    return degree*mod((-x/g)*u,p/g);
  }
  required(K>=0n&&L>=0n&&gap>0n&&gcd(gap,72930n)===1n,"gap must be positive and coprime to 72930");
  required(base.K==="0"&&base.L==="0"&&base.degree===7,"wrong seed");
  const Q=BigInt(base.modulus),H=Q/6n,n0=BigInt(base.root),U=BigInt(base.kPeriod),V=BigInt(base.lPeriod);
  required(Q===6n*H&&gcd(H,6n)===1n&&U%7n!==0n&&V%7n!==0n,"invalid modulus or period");
  required(powerFactor>0n&&gap%powerFactor===0n,"power factor must divide the gap");
  const degree=7n*powerFactor,t=shift(K,U,degree),w=shift(L,V,degree);
  const r=power(n0,gap/powerFactor,H)*power(2n,t/degree,H)%H*power(3n,w/degree,H)%H;
  let n=r;while(n%6n!==1n)n+=H;
  if(n<=H)n+=Q;
  const T=[first,second,horizontal].map(rows=>rows.reduce((p,row)=>lcm(p,BigInt(row[2])),1n));
  required(T[0]===43560000n&&T[1]===716040n&&T[2]===237600n&&T.every(p=>gcd(p,gap)===1n),"unexpected class periods");
  const common=T.reduce(lcm),rad=2n*3n*5n*11n*13n*17n;
  let q=common;while (gcd(q,rad)>1n)q/=gcd(q,rad);
  required(q===1n&&common%rad===0n,"incorrect period radical");
  function verify(rows,axis){
    const seen=new Uint8Array(Number(T[axis]));
    const b0=7n*(1n-translation)-translation;
    for(const [,a,e,ds] of rows){
      const d=BigInt(ds),E=BigInt(e), s=BigInt(a)+(axis===2?b0:-translation);
      const variable=mod(gap*s-(axis===2?w:t),E);
      for(let x=Number(variable);x<seen.length;x+=e)seen[x]=1;
      const k=axis===2?K:variable,ell=axis===2?variable:L+BigInt(axis)*gap;
      required(d>1n&&H%d===0n&&n>d,"invalid divisor");
      required(power(axis===2?3n:2n,E,d)===1n,"incorrect variable period");
      required(power(axis===2?2n:3n,axis===2?U:V,d)===1n,"incorrect fixed period");
      required((power(n,degree,d)*power(2n,k,d)*power(3n,ell,d)+1n)%d===0n,"failed transformed divisor");
    }
    required(seen.every(Boolean),"incomplete transformed line");
  }
  verify(first,0);verify(second,1);verify(horizontal,2);
  return {K:String(K),L:String(L),gap:String(gap),...(powerFactor===1n?{}:{powerFactor:String(powerFactor),degree:String(degree)}),gapRadical:String(rad),rowPeriods:T.map(String),
    jointRowPeriod:String(common),rowsChecked:[first.length,second.length,horizontal.length],root:String(n),modulus:String(Q)};
}

const args=process.argv.slice(2);
if(args.length!==0&&((args.length!==3&&args.length!==4)||args.some(a=>!/^\d+$/.test(a))))throw Error('usage: node nonadjacent.mjs [K L d [power-factor]]');
const [K,L,d,powerFactor=1n]=(args.length?args:['100','938','19']).map(BigInt);
const file=name=>new URL(name,import.meta.url);
const read=name=>JSON.parse(readFileSync(file(name),'utf8'));
const run=(name,...args)=>JSON.parse(execFileSync(process.execPath,[fileURLToPath(file(name)),...args],{encoding:'utf8'}));
const base=run('orthogonal.mjs','0','0'), oldPair=run('seventh-pair.mjs','0');
const result=nonadjacent(K,L,d,base,BigInt(oldPair.translation),read('compact-classes.json'),
  read('seventh-pair-classes.json'),read('orthogonal-classes.json'),powerFactor);
console.log(JSON.stringify(result,null,2));
