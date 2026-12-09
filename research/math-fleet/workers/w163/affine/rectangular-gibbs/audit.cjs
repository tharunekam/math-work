function audit(){
 let seed=0x16323, counts={pairs:0,weightChecks:0,strictPairGains:0,instances:0,steps:0,domainSteps:0,rangeSteps:0,globalGain:0,listSurvivors:0,meanSteps:0,sharp:0};
 const rnd=n=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%n};
 const rank=(rows,n)=>{let a=rows.slice(),k=0;for(let j=0;j<n;j++){let i=a.findIndex((v,i)=>i>=k&&((v>>j)&1));if(i<0)continue;[a[k],a[i]]=[a[i],a[k]];for(let t=k+1;t<a.length;t++)if((a[t]>>j)&1)a[t]^=a[k];k++}return k};
 const par=x=>{let p=0;while(x){p^=1;x&=x-1}return p};
 const tr=(a,n)=>Array.from({length:n},(_,j)=>a.reduce((v,r,i)=>v|(((r>>j)&1)<<i),0));
 const ker=(a,n)=>{let b=[];for(let x=1;x<1<<n;x++)if(a.every(r=>!par(r&x))&&rank([...b,x],n)>b.length)b.push(x);return b};
 const restrict=(a,b)=>a.map(r=>b.reduce((v,x,j)=>v|(par(r&x)<<j),0));
 const xor=(a,b)=>a.map((v,i)=>v^b[i]);
 const mat=(m,n)=>Array.from({length:m},()=>rnd(1<<n));
 const ck=(b,msg)=>{if(!b)throw Error(msg)};
 const wt=(r,t)=>1n<<BigInt(t*(12-r));
 for(let i=0;i<20000;i++){
   let m=1+rnd(6),n=1+rnd(6),a=mat(m,n),d=mat(m,n),b=xor(a,d),q=rank(d,n),ar=rank(a,n),br=rank(b,n),k=ker(d,n),l=ker(tr(d,n),m),u=rank(restrict(a,k),k.length),v=rank(restrict(tr(a,n),l),l.length);
   ck(ar+br>=q+u+v,"pair inequality");ck(u<=Math.min(ar,br)&&v<=Math.min(ar,br),"restriction");counts.pairs++;if(ar+br>q+u+v)counts.strictPairGains++;
   for(const t of [1,2,3]){let S=wt(0,t);ck((wt(u,t)+wt(v,t))*(S+wt(q,t))>=2n*S*(wt(ar,t)+wt(br,t)),"Gibbs pair");counts.weightChecks++}
 }
 for(let trial=0;trial<1200;trial++){
   let m=1+rnd(6),n=1+rnd(6),d=1+rnd(5),a=[mat(m,n)],s=1+rnd(3),rad=Math.floor(s/2),temp=1+rnd(2);
   for(let i=0;i<d;i++){const D=mat(m,n);a=a.concat(a.map(x=>xor(x,D)))}
   const list=a.map((v,i)=>rank(v,n)<=rad?i:-1).filter(i=>i>=0);
   const meanMode=trial%3===0;let beforeM=a.reduce((z,v)=>z+rank(v,n),0),initialM=beforeM,cost=0;
   const z=(xs,n)=>xs.reduce((z,v)=>z+wt(rank(v,n),temp),0n);
   let initialZ=z(a,n),gNum=1n,gDen=1n;
   for(;;){
     let j=a.findIndex((v,i)=>i>0&&rank(xor(v,a[0]),n)>0&&(meanMode||rank(xor(v,a[0]),n)<=s));if(j<0)break;
     let D=xor(a[j],a[0]),q=rank(D,n),k=ker(D,n),l=ker(tr(D,n),m);
     let ax=a.map(v=>restrict(v,k)),ay=a.map(v=>tr(restrict(tr(v,n),l),l.length)),zx=z(ax,k.length),zy=z(ay,n),old=z(a,n),mx=ax.reduce((z,v)=>z+rank(v,k.length),0),my=ay.reduce((z,v)=>z+rank(v,n),0),S=wt(0,temp);
     ck((zx>zy?zx:zy)*(S+wt(q,temp))>=2n*S*old,"global gain");
     ck(2*Math.min(mx,my)<=2*beforeM-q*a.length,"mean gain");
     let domain=meanMode?mx<=my:zx>=zy;
     if(domain){a=ax;n=k.length;counts.domainSteps++;beforeM=mx}else{a=ay;m=l.length;counts.rangeSteps++;beforeM=my}
     ck(a.every((v,i)=>v.every((w,h)=>w===a[i^j][h])),"killed direction");
     cost+=q;counts.steps++;counts.globalGain++;
     if(meanMode)counts.meanSteps++;else{gNum*=2n*S;gDen*=S+wt(q,temp)}
   }
   if(meanMode){ck(cost*a.length<=2*initialM,"mean total cost");ck(a.every(v=>v.every((w,i)=>w===a[0][i])),"constant");}
   else{ck(z(a,n)*gDen>=initialZ*gNum,"global product");ck(a.every(v=>rank(xor(v,a[0]),n)===0||rank(xor(v,a[0]),n)>s),"terminal threshold");if(list.length){let x=a[list[0]];ck(list.every(i=>a[i].every((w,h)=>w===x[h])),"rank list collapsed");counts.listSurvivors+=list.length}}
   counts.instances++;
 }
 for(let q=1;q<=8;q++){let M=Array.from({length:q},(_,i)=>1<<i),A=M.map(()=>0),k=ker(M,q),l=ker(tr(M,q),q);let a=rank(A,q),b=rank(M,q),u=rank(restrict(A,k),k.length),v=rank(restrict(tr(A,q),l),l.length),S=wt(0,1);ck(a+b===q+u+v,"sharp rank");ck((wt(u,1)+wt(v,1))*(S+wt(q,1))===2n*S*(wt(a,1)+wt(b,1)),"sharp weight");counts.sharp++}
 return counts
}
console.log(JSON.stringify(audit()));
