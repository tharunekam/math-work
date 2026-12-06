function audit(saved){
 const T=saved.T,S=saved.S,N=(2*(T+S)-1)**2;
 const spf=new Uint32Array(N+1);
 for(let p=2;p*p<=N;p++)if(spf[p]===0)for(let m=p*p;m<=N;m+=p)if(!spf[m])spf[m]=p;
 const memo=new Uint8Array(N+1), tables=saved.out.map(z=>({blocks:z.blocks,rows:[]}));
 let decisions=0, factorSteps=0,pairs=0,detChecks=0,slotChecks=0;
 function mask(d,B){if(memo[d])return memo[d]-1;let m=d,bits=0;while(m>1){let p=spf[m]||m;factorSteps++;if(p%4===1)for(let k=0;k<B.length;k++)if(B[k][0]<=p&&p<=B[k][1])bits|=1<<k;while(m%p===0)m/=p;}memo[d]=bits+1;return bits;}
 function norm(x,y){return (x*x+y*y)/2}
 function cmp(x,y){return x<y?-1:x>y?1:0}
 for(let t=0;t<tables.length;t++){
  const B=tables[t].blocks,need=(1<<B.length)-1;memo.fill(0);
  const rows=Array.from({length:S-1},(_,i)=>({s:i+2,witnesses:[],count:0}));
  for(let a=0;a<=T;a++)for(let b=0;b<=a;b++){
   for(let s=2;s<=S;s++){
    let ok=true;
    for(let i=-s;i<s&&ok;i++)for(let j=-s;j<s;j++){
     decisions++;if(mask(norm(2*(a+i)+1,2*(b+j)+1),B)!==need){ok=false;break}
    }
    if(!ok)break;
    const A=[],C=[];for(let i=0;i<s;i++)for(let j=0;j<s+1;j++){const x=2*i+1+2*a,y=2*j-1+2*b;A.push([(x+y)/2,(y-x)/2]);}
    for(let i=0;i<s+1;i++)for(let j=0;j<s;j++){const x=2*i,y=2*j;C.push([(x+y)/2,(y-x)/2]);}
    const hist={},vec=new Map(),F=new Map();
    for(const [x,y] of A)for(const [u,v] of C){const X=x-u,Y=y-v,d=BigInt(X)**2n+BigInt(Y)**2n;if(!d)throw Error("overlap");pairs++;hist[d]=(hist[d]||0)+1;vec.set(X+","+Y,[BigInt(X),BigInt(Y),d]);}
    for(const v of vec.values()){const k=String(v[2]);if(!F.has(k))F.set(k,[]);F.get(k).push(v);}
    let g=0n;const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a};
    let largest=0,arcSuff=true, chosenSupport={};
    for(const [k,vs] of F){
     const d=BigInt(k);g=gcd(g,d);largest=Math.max(largest,vs.length);
     const chosen=B.map(([lo,hi])=>{let m=Number(d),p0=0;while(m>1){const p=spf[m]||m;if(p%4===1&&lo<=p&&p<=hi){p0=p;break;}while(m%p===0)m/=p;}if(!p0)throw Error("coverage");return p0;});
     chosenSupport[k]=chosen;
     const prod=chosen.reduce((z,p)=>z*BigInt(p),1n), L=BigInt(2*s-1);if(prod*prod*d<=16n*L**6n)arcSuff=false;
     const roots=chosen.map(p=>{for(let x=1;x<p;x++)if((BigInt(x)**2n+1n)%BigInt(p)===0n)return BigInt(x);throw Error("split")});
     const groups=new Map();
     for(const [x,y] of vs){let key="";for(let i=0;i<chosen.length;i++){const p=BigInt(chosen[i]),r=roots[i];slotChecks++;if((x+r*y)%p===0n)key+="+";else if((x-r*y)%p===0n)key+="-";else throw Error("no slot");}if(!groups.has(key))groups.set(key,[]);groups.get(key).push([x,y]);}
     for(const G of groups.values())for(let i=0;i<G.length;i++)for(let j=i+1;j<G.length;j++)for(let l=j+1;l<G.length;l++){
      const [x,y]=G[i],u=G[j][0]-x,v=G[j][1]-y,w=G[l][0]-x,z=G[l][1]-y,det=u*z-v*w;
      if(det%prod!==0n||4n*d*det*det!==(u*u+v*v)*(w*w+z*z)*((u-w)**2n+(v-z)**2n)||det===0n)throw Error("det audit");detChecks++;
     }
     if(prod*prod*d>16n*L**6n&&vs.length>2**(B.length+1))throw Error("arc bound");
    }
    if(g!==1n)throw Error("gcd");
    const K=F.size;
    rows[s-2].count++;rows[s-2].witnesses.push({a,b,A,B:C,K,largest,arcSuff,hist,vectorHistogram:Object.fromEntries([...F].map(([k,v])=>[k,v.length])),chosenSupport});
   }
  }
  for(let i=0;i<rows.length;i++){const old=saved.out[t].rows[i],now=rows[i];if(now.count!==old.translations)throw Error("count discrepancy");
   if(now.count){    const best=now.witnesses.reduce((x,y)=>y.K<x.K||y.K===x.K&&y.a*y.a+y.b*y.b<x.a*x.a+x.b*x.b?y:x);
    if(best.K!==old.best.K||best.a!==old.best.a||best.b!==old.best.b||JSON.stringify(best.vectorHistogram)!==JSON.stringify(old.best.hist))throw Error("best discrepancy");
   }
  }
  tables[t].rows=rows;
 }
 return {decisions,factorSteps,pairs,detChecks,slotChecks,tables};
}
const fs=require('fs');console.log(JSON.stringify(audit(JSON.parse(fs.readFileSync(process.argv[2]||'translation-window-scan.json','utf8'))),null,2));
