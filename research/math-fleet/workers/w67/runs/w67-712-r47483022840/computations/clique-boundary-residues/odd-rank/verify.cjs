function oddGraphs(r){
 const n=r+2,p=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)p.push([i,j]);if(p.length>25)throw Error('brute size');const d=new Int8Array(n);let prev=0,count=0,sharp=0,nontrivial=0,edges=0;for(let v=0;v<2**p.length;v++){const code=v^(v>>1);if(v){const bit=31-Math.clz32(code^prev),sign=(code>>bit&1)?1:-1,[i,j]=p[bit];d[i]+=sign;d[j]+=sign;edges+=sign;}prev=code;if(d.some(y=>y>r))continue;count++;const loss=d.reduce((s,y)=>s+y*(r-y),0),rhs=2*edges-r*(r+1);if(loss<rhs)throw Error('local parity loss');if(rhs>0)nontrivial++;if(loss===rhs)sharp++;}return {r,count,sharp,nontrivial};
}
function oddFinite(n,r){
 const C=(n,k)=>{let v=1n;for(let i=1;i<=k;i++)v=v*BigInt(n+1-i)/BigInt(i);return v;},L=C(n,r-1),R=BigInt(r),A=BigInt((r-1)*(n-r)+r),m=BigInt(n-r),w=m-1n,base=A*L/(R*R),lossTerm=R*(R+1n)*C(n,r+2);
 function ok(E, extra){const z=R*E%L,t=m*E%R,Sres=t*(R-t),od=m*w*E-lossTerm,cut=extra&&od>0n?(od+w-1n)/w:0n,price=cut>Sres?cut:Sres;return R*R*E*E+z*(L-z)+L*price<=A*L*E;}
 function last(extra,hi){if(ok(hi,extra))return hi;let e=hi;while(e>0n&&!ok(e,extra))e--;return e;}
 const direct=last(false,base),odd=last(true,direct);return [n,r,String(base),String(direct),String(odd)];
}
const fs=require('node:fs'),path=require('node:path'),a=JSON.parse(fs.readFileSync(path.join(__dirname,'receipt.json'),'utf8'));for(const g of a.graphs)if(JSON.stringify(oddGraphs(g.r))!==JSON.stringify(g))throw Error('graph census');for(const row of a.finite)if(JSON.stringify(oddFinite(row[0],row[1]))!==JSON.stringify(row))throw Error('finite polynomial');console.log(JSON.stringify({graphs:a.graphs,caps:a.finite.length}));
