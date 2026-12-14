function witness(input){
 let t=input.rows.find(r=>r.si===2&&r.n===72);
 let N=([x,y],[u,v])=>(x-u)**2-(x-u)*(y-v)+(y-v)**2,rot=([x,y])=>[-y,x-y],orb=a=>[a,rot(a),rot(rot(a))],rep=a=>orb(a).sort((a,b)=>a[0]-b[0]||a[1]-b[1])[0],uniq=a=>[...new Map(a.map(x=>[rep(x).join(","),rep(x)])).values()],aa=uniq(t.A),bb=uniq(t.B),gcd=(a,b)=>b?gcd(b,a%b):a,best=null;
 for(let i=0;i<aa.length;i++)for(let j=i+1;j<aa.length;j++)for(let k=0;k<bb.length;k++)for(let l=k+1;l<bb.length;l++){let A=[...orb(aa[i]),...orb(aa[j])],B=[...orb(bb[k]),...orb(bb[l])],D=[...new Set(A.flatMap(a=>B.map(b=>N(a,b))))].sort((a,b)=>a-b);if((!best||D.length<best.palette.length)&&D.reduce(gcd,0)===1&&t.ps.every(p=>D.some(L=>L%p===0)))best={A,B,palette:D,primes:t.ps}}
 return best
}
console.log(JSON.stringify(witness(JSON.parse(require('fs').readFileSync(process.argv[2],'utf8'))),null,2));
