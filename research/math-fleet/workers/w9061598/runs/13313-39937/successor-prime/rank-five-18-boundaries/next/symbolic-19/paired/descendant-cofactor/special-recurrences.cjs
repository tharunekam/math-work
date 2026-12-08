"use strict";
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
function specialLift(seed){
 const C=(2n**3328n+1n)/((2n**256n+1n)*13313n*39937n),E=Array.from({length:30},(_,i)=>{const a=BigInt(2*i+1);return C*8n**a+3n**a}).reduce((a,b)=>a*b,1n),bits=E.toString(2);
 const norm=x=>{x%=C;return x<0n?x+C:x},gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a<0n?-a:a};
 const [kind,id,a,b]=seed.split(/\s+/),disc=Number(id),t0=BigInt(a);
 if(bits.length!==93991)throw Error('bad exponent');
 if(kind==="S"){let x=2n,y=t0,A=0n,B=1n;for(const bit of bits){const xy=norm(x*y-t0),aa=norm(A*A),c=norm(t0*aa+2n*A*B),d=norm(B*B-aa);if(bit==="1"){x=xy;y=norm(y*y-2n);A=norm(t0*c+d);B=-c;}else{y=xy;x=norm(x*x-2n);A=c;B=d;}}
  const q=norm(t0*A+2n*B),g=gcd(C,x-2n);if(q!==x||g!==1n)throw Error('scalar trace failure '+disc+' gcd '+g);
  return {kind,disc,outerBits:bits.length,residue:String(x),independent:String(q),gcd:String(g)};
 }
 if(kind!=="Q")throw Error('bad character');
 const D=BigInt(disc),t=[t0,BigInt(b)];let A=1n,B=0n;
 outer:for(;A*A<D;A+=2n){for(B=2n;A*A+B*B<=D;B+=2n)if(A*A+B*B===D)break outer;}
 if(A*A+B*B!==D)throw Error('bad quartic discriminant');
 const L=disc%8===1?D:-D,K=D*(B/2n)**2n;
 const mul=(x,y)=>{const u=x[0]*y[0],v=x[1]*y[1];return[norm(u-K*v),norm((x[0]+x[1])*(y[0]+y[1])-u+(L-1n)*v)]};
 const sq=x=>{const v=x[1]*x[1];return[norm(x[0]*x[0]-K*v),norm(2n*x[0]*x[1]+L*v)]};
 const add=(x,y)=>[norm(x[0]+y[0]),norm(x[1]+y[1])],sub=(x,y)=>[norm(x[0]-y[0]),norm(x[1]-y[1])],neg=x=>[-x[0],-x[1]],twice=x=>[norm(2n*x[0]),norm(2n*x[1])],two=[2n,0n];
 let x=two,y=t,a0=[0n,0n],b0=[1n,0n];
 for(const bit of bits){const mix=sub(mul(x,y),t),aa=sq(a0),c=add(mul(t,aa),twice(mul(a0,b0))),d=sub(sq(b0),aa);if(bit==="1"){x=mix;y=sub(sq(y),two);a0=add(mul(t,c),d);b0=neg(c);}else{y=mix;x=sub(sq(x),two);a0=c;b0=d;}}
 const q=add(mul(t,a0),twice(b0)),h=x[0]-2n,res=norm(h*h+L*h*x[1]+K*x[1]*x[1]),g=gcd(C,res);
 if(x[0]!==q[0]||x[1]!==q[1]||g!==1n)throw Error('quartic trace failure '+disc+' gcd '+g);
 return {kind,disc,outerBits:bits.length,residue:x.map(String),independent:q.map(String),norm:String(res),gcd:String(g)};
}
const rows=fs.readFileSync(path.join(__dirname,"special-seeds.txt"),"utf8").trim().split(/\r?\n/);
const lo=Number(process.argv[2]||0),hi=Number(process.argv[3]||rows.length);
for(let i=lo;i<hi;i++) {
 const result=specialLift(rows[i]),file=path.join(__dirname,"special-"+String(i).padStart(2,"0")+".json");
 if(fs.existsSync(file))assert.deepEqual(result,JSON.parse(fs.readFileSync(file)));
 console.log(JSON.stringify(result));
}
