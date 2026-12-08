'use strict';
function auditRepair(){
 let seed=0x1614bcd2;
 const rand=()=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return seed>>>0};
 const R=n=>rand()%n,parity=x=>{let z=0;while(x){z^=1;x&=x-1}return z};
 const rank=xs=>{let a=[];for(let x of xs){while(x){let k=31-Math.clz32(x);if(a[k])x^=a[k];else{a[k]=x;break}}}return a.filter(Boolean).length};
 const chk=(p,msg)=>{if(!p)throw Error(msg)};
 const out={patterns:0,evenTerms:0,instances:0,additions:0,repairs:0,repairDirections:0,jointFiberChecks:0,monoChecks:0,linkChecks:0,linkExpansionChecks:0,repairAfterAddition:0,bothColors:0,finiteStops:0};
 for(let t=0;t<=10;t++)for(let bits=0;bits<(1<<t);bits++){
   let E=0,O=0;for(let s=0;s<(1<<t);s++){let sign=(-1)**parity(s&bits);if(parity(s))O+=sign;else{E+=sign;out.evenTerms++}}
   let ee=1,oo=0;for(let j=0;j<t;j++){let z=(-1)**(bits>>j&1);[ee,oo]=[ee+z*oo,oo+z*ee]}
   let u=(bits===0?1<<t:0)+(bits===(1<<t)-1?1<<t:0);
   chk(E===ee&&O===oo&&2*E===u,"even-only identity");out.patterns++;
 }
 for(let m=4;m<=7;m++)for(let rep=0;rep<40;rep++){
   let n=1<<m,h=rep%2?2:4,e=1<<h,V=Array.from({length:n},(_,i)=>i),basis=Array.from({length:m},(_,i)=>1<<i),edges=[];
   for(let i=0;i<m;i++)for(let j=i+1;j<m;j++)edges.push([i,j]);
   let lab=edges.map(()=>R(e)),linear=edges.map(()=>R(2)),c0=R(2);
   const F=(x,y)=>{let f=0;for(let k=0;k<edges.length;k++){let [i,j]=edges[k];if(((x>>i&1)*(y>>j&1))^((x>>j&1)*(y>>i&1)))f^=lab[k]}return f};
   const Q=(x,y)=>{let f=F(x,y),v=c0;for(let i=0;i<h;i+=2)v^=(f>>i&1)*(f>>(i+1)&1);for(let k=0;k<edges.length;k++){let [i,j]=edges[k];v^=linear[k]*(((x>>i&1)*(y>>j&1))^((x>>j&1)*(y>>i&1)))}return v};
   const g=Array.from({length:n},()=>Array(n).fill(0));for(let x=0;x<n;x++)for(let y=x;y<n;y++)g[x][y]=g[y][x]=R(2);
   const C=(a,x,y)=>Q(a^x,a^y)^g[a][x]^g[a][y]^g[x][y];
   let U=V.slice(),P=[],A=[[],[]],repairs=[],addedAtLastRepair=-1,threshold=rep%3===0?0.28:rep%3===1?0.45:0.60;
   const inv=()=>{
     chk(P.length===0||rank(P.slice(1).map(x=>x^P[0]))===P.length-1,"global affine independence");
     chk(U.every(x=>!P.includes(x)),"reservoir disjoint");
     chk(new Set([...A[0],...A[1]]).size===A[0].length+A[1].length,"disjoint color groups");
     for(let b=0;b<2;b++)for(let i=0;i<A[b].length;i++)for(let j=i+1;j<A[b].length;j++){
       for(let k=j+1;k<A[b].length;k++){chk(C(A[b][i],A[b][j],A[b][k])===b,"group mono");out.monoChecks++}
       for(let x of U){chk(C(A[b][i],A[b][j],x)===b,"common reservoir");out.linkChecks++}
     }
     chk(rank(repairs.map(r=>r.s))===repairs.length,"repair independence");
     for(let j=0;j<repairs.length;j++)for(let k=j+1;k<repairs.length;k++)chk(!repairs[k].support.includes(repairs[j].deleted),"triangular deletion");
     chk(U.every(x=>repairs.every(r=>F(r.s,x)===r.fiber)),"nested fiber");
     let rows=[];for(let s of repairs)for(let k=0;k<h;k++)rows.push(basis.reduce((p,x,j)=>p|(((F(s.s,x)>>k)&1)<<j),0));
     chk(U.length<=(1<<(m-rank(rows))),"joint fiber rank bound");out.jointFiberChecks++;
   };
   const inAff=x=>P.length>0&&rank([...P.slice(1).map(y=>y^P[0]),x^P[0]])===P.length-1;
   for(let p=0;p<m+1&&U.length;p++){
     let changed=true;
     while(changed&&U.length){changed=false;let anchors=[...A[0],...A[1]];
       for(let mask=1;mask<(1<<anchors.length);mask++){
         if(parity(mask))continue;
         let support=anchors.filter((_,i)=>mask>>i&1),s=support.reduce((v,a)=>v^a,0);
         chk(s!==0,"affine even sum");
         let hist=Array(e).fill(0);for(let x of U)hist[F(s,x)]++;
         let collision=hist.reduce((a,b)=>a+b*b,0)/(U.length*U.length);
         if(collision<=threshold)continue;
         let fiber=hist.indexOf(Math.max(...hist)),old=U.length,deleted=support[0];
         U=U.filter(x=>F(s,x)===fiber);
         chk(U.length/old+1e-12>=collision&&U.length/old>threshold,"heavy fiber");
         A=A.map(a=>a.filter(x=>x!==deleted));
         if(addedAtLastRepair>=0&&P.length>addedAtLastRepair)out.repairAfterAddition++;
         addedAtLastRepair=P.length;repairs.push({s,fiber,deleted,support});out.repairs++;out.repairDirections++;inv();changed=true;break;
       }
     }
     const anchors=[...A[0],...A[1]],t=anchors.length;
     let choices=U.filter(x=>!inAff(x));if(!choices.length){out.finiteStops++;break}
     let a=choices[0],best=-1,nb=[[],[]];
     if(t===0){nb[0]=U.slice();best=U.length}else for(let x of choices){
       const ys=[[],[]];
       for(let y of U){
         let bits=anchors.reduce((z,v,i)=>z|(C(v,x,y)<<i),0);
         let uniform=bits===0||bits===(1<<t)-1;
         let E=0;for(let s=0;s<(1<<t);s++)if(!parity(s))E+=(-1)**parity(s&bits);
         chk(2*E===(uniform?1<<t:0),"all equal link expansion");out.linkExpansionChecks++;
         if(uniform)ys[bits===0?0:1].push(y);
       }
       let deg=ys[0].length+ys[1].length;if(deg>best){best=deg;a=x;nb=ys}
     }
     if(best<=0){out.finiteStops++;break}
     let b=nb[0].length>=nb[1].length?0:1;
     chk(nb[b].length*2>=best,"color half");
     let prior=nb[b].length;U=nb[b].filter(x=>x!==a);
     chk(U.length>=prior-1,"delete selected loop");
     P.push(a);A[b].push(a);out.additions++;inv();
   }
   if(A[0].length&&A[1].length)out.bothColors++;
   out.instances++;
 }
 return out;
}
console.log(JSON.stringify(auditRepair()));
