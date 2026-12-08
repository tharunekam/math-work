import fs from 'node:fs';
function verify(rows,proj){
 const assert=(x,msg)=>{if(!x)throw Error(msg)};
 const gcd=(x,y)=>{while(y){[x,y]=[y,x%y]}return x;};
 const pmin=q=>{for(let d=2;d*d<=q;d++)if(q%d===0)return d;return q;};
 const map=new Map(proj.map(x=>[x.slice(0,2).join(","),x]));
 assert(rows.length===182&&map.size===182&&proj.length===182,"input");
 let out=[],divisorTests=0,unitTests=0,gridTests=0,compositeUnitTests=0,compositeGridTests=0;
 for(let [m,c] of rows){
   let [mm,cc,h,a,b,r,q]=map.get([m,c].join(","));
   let L=m-h-r,ell=Math.ceil(L/a);
   assert(mm===m&&cc===c&&a>=2&&b>=2&&h>=1&&h<=4&&r>=2&&c===a*b+h+r&&m<c&&Math.max(a,b)<L&&L<=a*b&&b<=q*q&&q<ell&&r<=q+1&&pmin(q)===q,"original");
   for(let x=1;x<=a;x++){divisorTests++;assert(L%x!==0||L/x>b,"divisor");}
   let lo=1;while(lo*lo<b)lo++;
   let eligible=[];for(let k=Math.max(lo,2);k<ell;k++)if(pmin(k)>=r-1&&r<=k+1)eligible.push(k);
   assert(eligible.length&&eligible.includes(q),"eligible");
   let k=eligible[0],comp=eligible.find(x=>pmin(x)<x)||0;
   // Independent check of all slope differences, without relying on the least-prime-factor test.
   function checkGrid(k){
     let units=0,grid=0;
     assert(k*k>=b&&k<ell&&r<=k+1,"size");
     for(let i=0;i<r-1;i++)for(let j=i+1;j<r-1;j++){units++;assert(gcd(j-i,k)===1,"unit");}
     // The first b row-major grid points: test each of r line partitions,
     // explicitly finding at least one repeated line in the whole B set.
     for(let d=-1;d<r-1;d++){
       let counts=new Uint32Array(k);
       for(let z=0;z<b;z++){let x=Math.floor(z/k),y=z%k,idx=d<0?x:((y-d*x)%k+k)%k;counts[idx]++;grid++;}
       assert(counts.some(n=>n>=2),"surjectivity");
     }
     return [units,grid];
   }
   let [u,g]=checkGrid(k);unitTests+=u;gridTests+=g;
   if(comp){let [u2,g2]=checkGrid(comp);compositeUnitTests+=u2;compositeGridTests+=g2;}
   out.push([m,c,h,a,b,r,q,k,comp,ell]);
 }
 return {out,summary:{pairs:out.length,smaller:out.filter(x=>x[7]<x[6]).length,compositeOptions:out.filter(x=>x[8]>0).length,compositeMinima:out.filter(x=>pmin(x[7])<x[7]).length,oldSum:out.reduce((s,x)=>s+x[6],0),newSum:out.reduce((s,x)=>s+x[7],0),maxNewQ:Math.max(...out.map(x=>x[7])),divisorTests,unitTests,gridTests,compositeUnitTests,compositeGridTests}};
}
function markedTail(rows){
 let parts=[];function gen(a){if(a.length===5){parts.push(a);return;}for(let i=0;i<=1+Math.max(...a);i++)gen([...a,i]);}gen([0]);if(parts.length!==52)throw Error("partitions");
 const pc=n=>{let c=0;while(n){n&=n-1;c++;}return c};let tests=0,hits=[];
 for(let [m,c] of rows){let div={};const pairs=n=>{if(!div[n]){let d=[];for(let x=2;x*x<=n;x++)if(n%x===0){d.push([x,n/x]);if(x*x!==n)d.push([n/x,x]);}div[n]=d;}return div[n];};
 let hit=null;outer:for(let d=2;d<=40;d++){for(let a=2;a*a<=c-d;a++){if((c-d)%a)continue;let b=(c-d)/a;if(b+d>=m)continue;
 for(let part of parts){let t=Math.max(...part)+1,h=d-t;if(h<1)continue;
 let B=(u,v)=>pc((1<<part[0])|(1<<part[3])|(1<<part[4])|(u?1<<part[1]:0)|(v?1<<part[2]:0));
 for(let r=Math.max(0,h-b+1);r<=Math.min(h,a-1);r++){let s=h-r;tests++;let bad=false;
 check:for(let j=0;j<=r;j++)for(let k=0;k<=s;k++)for(let U=0;U<=1;U++)for(let V=0;V<=1;V++){
 let loX=Math.max(2,j+U),hiX=j+(U?a-r:0),loY=Math.max(2,k+V),hiY=k+(V?b-s:0);if(loX>hiX||loY>hiY)continue;
 for(let [x,y] of pairs(m-j-k-B(U,V)))if(loX<=x&&x<=hiX&&loY<=y&&y<=hiY){bad=true;break check;}
 }
 if(!bad){hit={m,c,a,b,r,s,part:part.join("")};break outer;}
 }}}}if(hit)hits.push(hit);}
 return {pairs:rows.length,partitionTests:tests,hits};
}
const rows=fs.readFileSync('residuals.csv','utf8').trim().split('\n').slice(1).map(x=>x.split(',').map(Number));
const proj=JSON.parse(fs.readFileSync('original-projection.json','utf8'));
console.log(JSON.stringify({grid:verify(rows,proj),marked_tail:markedTail(rows)},null,2));
