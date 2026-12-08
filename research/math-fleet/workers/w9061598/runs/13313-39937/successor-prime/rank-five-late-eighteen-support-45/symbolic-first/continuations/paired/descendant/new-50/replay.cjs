function scalarLift(t,e,n){const mod=x=>{x%=n;return x<0n?x+n:x};const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a<0n?-a:a};let x=2n,y=t,A=0n,B=1n;for(const bit of e.toString(2)){const m=mod(x*y-t),aa=mod(A*A),c=mod(t*aa+2n*A*B),d=mod(B*B-aa);if(bit==='1'){x=m;y=mod(y*y-2n);A=mod(t*c+d);B=-c}else{y=m;x=mod(x*x-2n);A=c;B=d}}const q=mod(t*A+2n*B),g=gcd(n,x-2n);if(x!==q||g!==1n)throw Error('failed split trace '+g);return {bits:e.toString(2).length,result:String(x),direct:String(q),gcd:String(g)} }
function buildExponent(families) {
 const C=(2n**3328n+1n)/((2n**256n+1n)*13313n*39937n);
 let tree=[];
 for (const [j,d] of families) for (let a=1n;a<=59n;a+=2n)
   tree.push((BigInt(j)*BigInt(d))**a*C+(BigInt(d)+1n)**a);
 while(tree.length>1){const next=[];for(let i=0;i<tree.length;i+=2)next.push(i+1===tree.length?tree[i]:tree[i]*tree[i+1]);tree=next;}
 return tree[0];
}
const fs=require('node:fs'),path=require('node:path'),assert=require('node:assert/strict');const lines=n=>fs.readFileSync(path.join(__dirname,n),'utf8').trim().split(/\r?\n/).map(s=>s.trim().split(/\s+/));
const pairs=lines('families.txt'),seeds=lines('trace-seeds.txt'),C=(2n**3328n+1n)/((2n**256n+1n)*13313n*39937n),E=buildExponent(pairs);
assert.equal(pairs.length,50);assert.equal(pairs.reduce((s,a)=>s+Number(a[2]),0),12004);assert.equal(seeds.length,20);
for(let i=Number(process.argv[2]||0);i<Number(process.argv[3]||20);i++){
 const [d,t]=seeds[i],v={i,d:Number(d),...scalarLift(BigInt(t),E,C)},p=path.join(__dirname,'trace-'+String(i).padStart(2,'0')+'.json');
 if(fs.existsSync(p))assert.deepEqual(v,JSON.parse(fs.readFileSync(p)));console.log(JSON.stringify(v));
}
