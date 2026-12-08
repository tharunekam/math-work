'use strict';
function movingSingularHosts(cover,k) {
 const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a),mod=(a,n)=>(a%n+n)%n,out=[],seen=new Map();
 function canonical(q,n){const vals=[];for(const a of q)for(const s of [-1,1])vals.push(q.map(v=>mod(s*(v-a),n)).sort((a,b)=>a-b));vals.sort((a,b)=>{for(let i=0;i<a.length;i++)if(a[i]!==b[i])return a[i]-b[i];return 0;});return vals[0];}
 for(const [i,v] of cover.terminal.entries()){if(v.d!==1||v.H.length!==k)continue;
  const width=Math.max(...v.P.map(q=>q[0]))-Math.min(...v.P.map(q=>q[0]));
  for(let d=1;d<=2*width;d++){const n=v.h*d;
   for(let z=0;z<n;z++){const t=v.P.map(([a,b])=>mod(a*z+b*d,n)),g=t.map(r=>r-t[0]).reduce(gcd,n),m=n/g;
    const S=canonical(t.map(x=>mod(x-t[0],n)/g),m);if(new Set(S).size!==5)continue;
    const lengths=new Set(S.flatMap((x,j)=>S.slice(0,j).map(y=>Math.min(x-y,m-x+y))));if(lengths.size!==k)continue;
    const tag=m+':'+S.join(',');if(!seen.has(tag)){seen.set(tag,out.length);out.push({h:m,P:S.map(q=>[q]),H:[...lengths],d:0,charts:[]});}
    const s=out[seen.get(tag)];if(!s.charts.includes(i))s.charts.push(i);
   }
  }
 }
 return out;
}
module.exports={movingSingularHosts};
