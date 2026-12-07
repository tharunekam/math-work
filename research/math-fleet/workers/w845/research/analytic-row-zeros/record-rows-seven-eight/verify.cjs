'use strict'
const fs=require('node:fs'),path=require('node:path'),{B,test}=require('./plane.cjs')
const cases=JSON.parse(fs.readFileSync(path.join(__dirname,'disks.json'),'utf8'))
const record=JSON.parse(fs.readFileSync(path.join(__dirname,'record136.json'),'utf8'))
const S=10n**18n,D=1000n,abs=v=>v<0n?-v:v,up=(a,b)=>(a+b-1n)/b
function sq(a){if(a<2n)return a;let r=1n<<BigInt(Math.ceil(a.toString(2).length/2));for(;;){const s=(r+a/r)>>1n;if(s>=r)return r;r=s}}
function norm(x,y,q){return sq((x*x+y*y)*S*S/(q*q))}
function choose(n,k){let u=1n;for(let j=1;j<=k;j++)u=u*BigInt(n-j+1)/BigInt(j);return u}
if(20n*B*(9n*2400n+200n)**8n*92n**2400n>=100n**2400n||92n*(9n*2401n+200n)**8n*20n>=19n*100n*(9n*2400n+200n)**8n)throw Error('finite unsigned remainder')
function check(k,row,stats){
 const [w,ix,iy,di]=row,a=[1n,...[...w].map(v=>v==='+'?1n:-1n)],n=w.length,x=BigInt(ix),y=BigInt(iy),d=BigInt(di)
 let base=sq(x*x+y*y);if(base*base<x*x+y*y)base++
 const R=base+d,pow=[1n],p=[[1n,0n]]
 for(let j=1;j<=2*n+8;j++){pow.push(pow.at(-1)*D);const [u,v]=p.at(-1);p.push([u*x-v*y,u*y+v*x])}
 let lin=0n,err=0n
 for(let j=0;j<=n;j++){let u=0n,v=0n;for(let i=j;i<=n;i++){const b=a[i]*choose(i,j)*pow[n-(i-j)];u+=b*p[i-j][0];v+=b*p[i-j][1]}
 if(j===1)lin=norm(u*d,v*d,pow[n+1]);else err+=up(S*(abs(u)+abs(v))*d**BigInt(j),pow[n+j])}
 let block=0n
 for(let s=0;s<32;s++){let u=pow[5],v=0n;for(let i=1;i<6;i++){const b=(s>>(i-1)&1?1n:-1n)*pow[5-i];u+=b*p[i][0];v+=b*p[i][1]}const z=norm(u,v,pow[5])+1n;if(z>block)block=z}
 for(let i=0;i<6;i++)block+=up(S*(R**BigInt(i)-base**BigInt(i)),pow[i])
 err+=up(block*R**BigInt(n+1)*pow[6],pow[n+1]*(pow[6]-R**6n))
 if(lin<=err)throw Error('linear comparison '+w)
 const margin=lin-err;if(margin<stats.min)stats.min=margin
 function visit(X,Y,W,dep){if(test(k,X,Y,W,stats))return; if(dep===0)throw Error('unclosed disk '+w);const t=(W+1n)/2n;for(const dx of [-t,t])for(const dy of [-t,t])visit(X+dx,Y+dy,t,dep-1)}
 visit(x*B/D,y*B/D,(d*B+D-1n)/D+2n,4)
}
const out=[]
for(const {row,root,leaves} of cases){
 if(!record.rows[row-1].startsWith(root))throw Error('mismatched record')
 const set=new Set(leaves.map(v=>v[0]));if(set.size!==leaves.length)throw Error('duplicate leaf')
 const max=Math.max(...leaves.map(d=>d[0].length));let counts=0
 function cover(w){if(set.has(w)){counts++;return}if(w.length===max)throw Error('missing word');cover(w+'-');cover(w+'+')}
 cover(root);if(counts!==leaves.length)throw Error('unreachable word')
 const stats={squares:0,sign_nodes:0,min:S}
 for(const d of leaves)check(row,d,stats)
 out.push({row,root,leaves:leaves.length,maximum_length:max,certified_squares:stats.squares,sign_nodes:stats.sign_nodes,minimum_rouche_lower_millionths:Number(stats.min*1000000n/S),unshifted_failure_bound:20000})
}
console.log(JSON.stringify(out,null,2))
