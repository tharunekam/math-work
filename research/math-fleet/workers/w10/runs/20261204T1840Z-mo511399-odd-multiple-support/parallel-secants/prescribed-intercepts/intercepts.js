function interceptCensus(ns){
 function gcd(a,b){if(a<0n)a=-a;if(b<0n)b=-b;while(b){const x=a%b;a=b;b=x;}return a;}
 function root(n){if(n<0n)return null;if(n<2n)return n;let x=1n<<BigInt((n.toString(2).length+1)>>1);while(true){const y=(x+n/x)>>1n;if(y>=x)return x*x===n?x:null;x=y;}}
 function factor(n){const p=[];for(let q=2n;q*q<=n;q=q===2n?3n:q+2n){let j=0;while(n%q===0n){n/=q;j++;}if(j)p.push([q,j]);}if(n>1n)p.push([n,1]);return p;}
 function divisors(fs){const out=[1n];for(const [p,e] of fs){const base=out.slice();let a=1n;for(let i=0;i<e;i++){a*=p;for(let d of base)out.push(d*a);}}return out;}
 function restrict(fs,n){const a=[];for(const [p]of fs){let e=0;while(n%p===0n){n/=p;e++;}if(e)a.push([p,e]);}if(n!==1n)throw Error("support");return a;}
 const old=new Set(["1,3,4"]);for(let k=0;k<=150;k++){let n=k===0?50:12,U=[0n,1n];for(let j=0;j<2*n;j++)U.push(BigInt(k+2)*U.at(-1)-U.at(-2)+2n);
  for(let j=2;j<=n;j++)for(let i=1;i<j;i++)if(gcd(BigInt(i),BigInt(j))===1n&&U[j]<=5000n&&U[i+j]<=100000000n)old.add([U[i],U[j],U[i+j]].join(","));}
 const stats={intercepts:0,primitive:0,priorProducts:0,priorCurves:0,newModels:0,divisorInputs:0,exactSquares:0,fullLines:0,fullSolutions:0},hits=[],controls=[],triads=[];
 for(let nv of ns){const n=BigInt(nv);if(n<=1n)continue;stats.intercepts++;
  const map=new Map(factor(n-1n));for(let [p,e]of factor(n+1n))map.set(p,(map.get(p)||0)+e);const fs=[...map],H=n*n-1n,
   square=divisors(fs.map(([p,e])=>[p,Math.floor(e/2)])).map(t=>t*t).sort((a,b)=>a<b?-1:1),seen=new Set;
  function evaluate(a,b,c,ctrl=false){const abc=[a,b,c].sort((x,y)=>x<y?-1:1),key=abc.join(",");if(seen.has(key))return;seen.add(key);
   [a,b,c]=abc;const C=a*b*c,A=a+b+c,B=a*b+a*c+b*c;if(H%C||(!ctrl&&(a===b||b===c))||gcd(gcd(a,b),c)!==1n||(A*A-4n*B)%C)return;
   stats.primitive++;const W=H/C,wf=restrict(fs,W);if(!ctrl&&(W<=5000000n||(W<=10n**12n&&wf.every(([p])=>p<=13n)))){stats.priorProducts++;return;}
   if(!ctrl&&old.has(key)){stats.priorCurves++;return;}stats.newModels++;
   const ds=divisors(wf),ys=new Map;for(const x of ds){stats.divisorInputs++;const z=(1n+a*x)*(1n+b*x)*(1n+c*x),v=root(z);if(v===null)continue;stats.exactSquares++;
    for(let y of [v,-v]){if((y-n)%x)continue;const m=(y-n)/x;if(m>=0n)continue;const arr=ys.get(m)||[];arr.push([x.toString(),y.toString()]);ys.set(m,arr);}
   }
   const lines=[...ys].filter(([m,list])=>list.length>=3).map(([m,list])=>({m:String(m),site:list}));stats.fullLines+=lines.length;
   if(lines.length&&!ctrl)triads.push({abc:abc.map(String),n:String(n),lines});
   for(let i=0;i<lines.length;i++)for(let j=i+1;j<lines.length;j++){const xx=[...lines[i].site,...lines[j].site].map(x=>x[0]);if(new Set(xx).size<6)continue;
    const r={abc:abc.map(String),n:String(n),lines:[lines[i],lines[j]]};if(ctrl)controls.push(r);else{stats.fullSolutions++;hits.push(r);}
   }
  }
  if(n===1040171n)evaluate(1n,1n,24n,true);
  for(let i=0;i<square.length;i++)for(let j=i+1;j<square.length;j++){const a=square[i],b=square[j];if(gcd(a,b)!==1n||H%(a*b))continue;
   const target=gcd(H/(a*b),(a-b)*(a-b));for(const c of divisors(restrict(fs,target)))evaluate(a,b,c);
  }
 }
 return {stats,hits,controls,triads};
}

if(require.main===module){const d=249641040,ns=[];for(let i=1;i*i<=d;i++)if(d%i===0){ns.push(i);if(i*i!==d)ns.push(d/i);}console.log(JSON.stringify(interceptCensus(ns),null,2));}
