function checkDeletions(words) {
 const n=18, all=(1<<n)-1, masks=[], ix=new Map();
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++){
  let m=1<<a|1<<b|1<<c;ix.set(m,masks.length);masks.push(m);
 }
 const pop=x=>{let p=0;while(x){p++;x&=x-1;}return p;};
 const result={families:0,roots:0,matchings:0,withinOne:0,distinctDeletionsTested:0,twin6:0,cross9:0,rootSpoke1:0,ordinary333:0,core218:0,witnesses:[]};
 for(const [ordinal,w] of words.entries()){
  const F=Uint8Array.from(w,Number);
  if(w.length!==816||F.reduce((a,b)=>a+b,0)!==485)throw Error('invalid word');
  result.families++;
  function nb(a,b){const p=1<<a|1<<b;let s=0;for(let i=0;i<n;i++)if(!(p>>i&1)&&F[ix.get(p|1<<i)])s|=1<<i;return s;}
  function twinLoss(a,b){const p=1<<a|1<<b;let miss=-1;
   for(let i=0;i<n;i++)if(!(p>>i&1))for(let j=i+1;j<n;j++)if(!(p>>j&1)){
    const q=1<<i|1<<j,l=ix.get(q|1<<a),r=ix.get(q|1<<b);
    if(F[l]===F[r])continue;if(miss!==-1)return -2;miss=F[l]?l:r;
   }
   return miss;
  }
  for(let a=0;a<n;a++)for(let b=a+1;b<n;b++){
   const W=nb(a,b),root=1<<a|1<<b;if(pop(W)!==12)continue;result.roots++;
   const out=Array.from({length:n},(_,i)=>i).filter(i=>!((root|W)>>i&1));
   for(let h=1;h<4;h++){
    result.matchings++;const x=out[0],X=out[h],[y,Y]=out.filter(v=>v!==x&&v!==X);
    const l=twinLoss(x,X),r=twinLoss(y,Y);if(l===-2||r===-2||(l>=0&&r>=0&&l!==r))continue;
    const P=1<<x|1<<X,Q=1<<y|1<<Y;result.withinOne++;
    const forced=Math.max(l,r);
    for(let it=forced<0?0:forced,end=forced<0?816:forced+1;it<end;it++){
     const e=masks[it];if(!F[it]||(e&root)===root)continue;
     if((l<0&&pop(e&P)===1)||(r<0&&pop(e&Q)===1))continue;
     result.distinctDeletionsTested++;F[it]=0;
     const L=nb(x,X),M=nb(y,Y);
     if(pop(L)===6&&pop(M)===6&&((L|M)&~W)===0){
      result.twin6++;let cross=nb(x,y);
      if(pop(cross)===9){result.cross9++;
       if(pop(cross&root)===1&&pop(cross&W)===8){result.rootSpoke1++;
        const removed=1<<X|1<<Y;let edges=0,old=0,Wcount=0;
        for(let i=0;i<816;i++)if(F[i]&&!(masks[i]&removed)){
         edges++;if(!(masks[i]&root))old++;if((masks[i]&W)===masks[i])Wcount++;
        }
        if(edges===333){result.ordinary333++;
         if(old===218&&Wcount===134){result.core218++;result.witnesses.push({ordinal,a,b,x,X,y,Y,removedTriple:it});}
        }
       }
      }
     }
     F[it]=1;
    }
   }
  }
 }
 return result;
}
function checkOrbit(words) {
 const masks=[];for(let a=0;a<18;a++)for(let b=0;b<a;b++)for(let c=0;c<b;c++)masks.push(1<<a|1<<b|1<<c);
 const lex=masks.slice().sort((a,b)=>{for(let j=0;j<18;j++)if(((a^b)>>j)&1)return ((b>>j)&1)-((a>>j)&1);return 0;});
 let roots=0,orbits=0,near=0,duplicates=0,cross=0,root1=0;
 for(const w of words){const F=new Set(lex.filter((m,i)=>w[i]==='1'));
  for(let a=0;a<18;a++)for(let b=a+1;b<18;b++){const r=1<<a|1<<b;
   const N=Array.from({length:18},(_,i)=>i).filter(i=>F.has(r|1<<i));if(N.length!==12)continue;roots++;
   const W=N.reduce((m,i)=>m|(1<<i),0),out=Array.from({length:18},(_,i)=>i).filter(i=>!( (W|r)>>i&1 ));
   for(let h=1;h<4;h++){const u=out[0],U=out[h],[v,V]=out.filter(x=>x!==u&&x!==U);
    const P=1<<u|1<<U,Q=1<<v|1<<V;
    const images=(m,T)=>(m&T)!==0&&(m&T)!==T?m^T:m;let lost=-1,ok=true;const fixed=[];
    for(const m of F){let p=images(m,P),q=images(m,Q),pq=images(p,Q);const O=[...new Set([m,p,q,pq])];if(O.length===1){if((m&r)!==r)fixed.push(m);continue;}
     const present=O.filter(x=>F.has(x));if(present.length===O.length)continue;
     if(present.length!==1||lost>=0&&lost!==m){ok=false;break;}lost=m;
    }
    if(!ok)continue;orbits++;for(const m of lost<0?fixed:[lost]){if((m&r)===r)continue;near++;F.delete(m);
     const s=(p)=>Array.from({length:18},(_,i)=>i).filter(i=>F.has(p|1<<i));
     let a1=s(P),a2=s(Q);if(a1.length===6&&a2.length===6&&[...a1,...a2].every(i=>W>>i&1)){
       duplicates++;let z=s(1<<u|1<<v);if(z.length===9){cross++;if(z.filter(i=>r>>i&1).length===1)root1++;}
     }F.add(m);
    }
   }
  }
 }
 return {roots,orbits,near,duplicates,cross,root1};
}
const fs=require('node:fs'),crypto=require('node:crypto');
const text=fs.readFileSync(process.argv[2],'utf8');
if(crypto.createHash('sha256').update(text).digest('hex')!=='b7c3b749cfc9122f0dce5d07bb1e743afb64feb496b299a3ffeee21a0462d970')throw Error('E485 corpus hash');
const words=text.trim().split(/\s+/),a=checkDeletions(words),b=checkOrbit(words);
if(a.roots!==812||b.roots!==a.roots||a.distinctDeletionsTested!==b.near||a.twin6!==b.duplicates||a.cross9!==b.cross||a.rootSpoke1!==b.root1||b.root1!==0)throw Error('inconsistent');
console.log(JSON.stringify({pairwise:a,orbit:b},null,2));
