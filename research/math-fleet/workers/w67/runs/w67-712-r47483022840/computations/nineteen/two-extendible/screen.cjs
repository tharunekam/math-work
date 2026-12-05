const fs=require('node:fs');
const {gunzipSync}=require('node:zlib');
const {createHash}=require('node:crypto');
function checkTwo(raw) {
 const N=18,T=[],ID=new Int16Array(N*N*N),masks=[];
 for(let i=0;i<N;i++)for(let j=i+1;j<N;j++)for(let k=j+1;k<N;k++) {
   const id=T.length;T.push([i,j,k]);masks.push((1<<i)|(1<<j)|(1<<k));for(const [a,b,c] of [[i,j,k],[i,k,j],[j,i,k],[j,k,i],[k,i,j],[k,j,i]])ID[(N*a+b)*N+c]=id;
 }
 const typed=Int32Array.from(masks),tri=T.length,seen=new Uint8Array(tri),bl=new Int32Array(tri),D=new Uint32Array(N*N);
 const first=x=>31-Math.clz32(x&-x);
 let count=0,weak=0,all=0,hits=0,two=0;
 const survivors=[];
 function flip(i,j,k){D[i*N+j]^=1<<k;D[j*N+i]^=1<<k;D[i*N+k]^=1<<j;D[k*N+i]^=1<<j;D[j*N+k]^=1<<i;D[k*N+j]^=1<<i;}
 function has(i,j,k){return seen[ID[(i*N+j)*N+k]];}
 for(let row=0;row<raw.length/102;row++) {
   D.fill(0);for(let j=0;j<tri;j++){seen[j]=(raw[row*102+(j>>3)]>>(j&7))&1;if(seen[j])flip(...T[j]);}
   for(let e=0;e<tri;e++)if(seen[e]) {
     count++;seen[e]=0;flip(...T[e]);const plus=[];
     for(let p=0;p<tri;p++)if(!seen[p]){
       const [a,b,c]=T[p];bl[p]=D[a*N+b]&D[a*N+c]&D[b*N+c];if(!bl[p])plus.push(p);
     }
     if(!plus.includes(e))throw Error("invalid deletion");let caseWeak=false,caseFull=false;
     for(let z=0;z<3;z++){const c=T[e][z],a=T[e][(z+1)%3],b=T[e][(z+2)%3];
       for(let x=0;x<N;x++)if(x!==a&&x!==b&&x!==c){
        const f=ID[(N*a+b)*N+x],A=bl[f];if(seen[f]||!A||(A&(A-1))||!has(a,c,x)||!has(b,c,x))continue;
        caseWeak=true;weak++;const w=first(A);
        let valid=true;
        for(const g of plus){
          const U=typed[g]&typed[f],q=typed[g]^U,p=typed[f]^U;if(!q||(q&(q-1))||!p||(p&(p-1))||(typed[g]&A)){valid=false;break}
          if(!has(first(q),first(p),first(U))||!has(first(q),first(p),first(U&(U-1)))){valid=false;break}
        }
        if(valid){all++;caseFull=true;survivors.push([row,e,f,w]);}
       }
     }
     if(caseWeak)hits++;if(caseFull)two++;seen[e]=1;flip(...T[e]);
   }
 }
 return {rows:raw.length/102,removals:count,weak_pair_count:weak,weak_surviving_removals:hits,strong_pair_count:all,strong_surviving_removals:two,survivors};
}
const bytes=gunzipSync(fs.readFileSync(process.argv[2]));if(createHash('sha256').update(bytes).digest('hex')!=='c8d03e2005eed1fcc5617f7c6305da317696f1e072eac743dc8cdcba59426257')throw Error('unexpected parent catalog');
const r=checkTwo(bytes);fs.writeFileSync(process.argv[3],JSON.stringify(r.survivors)+'\n');delete r.survivors;console.log(JSON.stringify(r));
