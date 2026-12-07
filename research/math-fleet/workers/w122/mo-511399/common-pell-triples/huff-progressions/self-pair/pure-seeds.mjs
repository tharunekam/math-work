import assert from 'node:assert/strict';
import fs from 'node:fs';
const gcd=(a,b)=>{while(b){const t=a%b;a=b;b=t;}return a;};
export function squareSum(rmax,emit=null){assert(rmax*rmax<Number.MAX_SAFE_INTEGER);const sp=new Uint32Array(rmax+2);for(let p=2;p*p<=rmax+1;p++)if(!sp[p])for(let t=p*p;t<=rmax+1;t+=p)if(!sp[t])sp[t]=p;
 const rows=new Map;let visits=0,solutions=0,top=0;for(let r=2;r<=rmax;r++){
 const fs=new Map;for(let v of [r-1,r+1])while(v>1){const p=sp[v]||v;fs.set(p,1+(fs.get(p)||0));v/=p;}const ds=[1];for(const[p,e]of fs){const n=ds.length;let pw=1;for(let j=1;j<=e;j++){pw*=p;for(let i=0;i<n;i++)if(ds[i]*pw<r)ds.push(ds[i]*pw);}}
 const R=r*r-1;for(const d of ds){visits++;const h=R/d;if((d+h)%2)continue;const t=(h+d)/2,s=(h-d)/2;if(s<=r)continue;const Z=BigInt(s),B=Z*Z-1n,A=BigInt(R),x=gcd(A,B),a=A/x,b=B/x;assert(BigInt(t)**2n===A+Z*Z);if(emit)emit([String(a),String(b),String(x),r,s,t]);const key=a+','+b;let row=rows.get(key);if(!row)rows.set(key,row=[]);row.push([r,s,t,String(x)]);top=Math.max(top,row.length);solutions++;}
 }const hist={},rich=[];for(const[key,row]of rows){hist[row.length]=(hist[row.length]||0)+1;if(row.length>=2)rich.push({abc:[...key.split(','),String(key.split(',').map(BigInt).reduce((a,b)=>a+b))],seeds:row});}return {rmax,visits,solutions,models:rows.size,hist,rich,max:top};}

if (process.argv[2]) {
  const limit=Number(process.argv[2]);
  const pure=fs.openSync('pure.txt','w'), full=fs.openSync('self-seeds.txt','w');
  const result=squareSum(limit, row=>{
    fs.writeSync(full,row.join(' ')+'\n');
    const [a,b,x,r,s,t]=row;
    const y=BigInt(r)*BigInt(s)*BigInt(t);
    fs.writeSync(pure,a+' '+b+' '+x+':'+y+'\n');
  });
  fs.closeSync(pure);fs.closeSync(full);
  fs.writeFileSync('self-pair.json',JSON.stringify(result)+'\n');
}
