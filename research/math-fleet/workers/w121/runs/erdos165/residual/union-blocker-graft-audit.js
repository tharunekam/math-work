function pop(x){let k=0;while(x){x&=x-1;k++}return k}

function independent(A,S){for(let u=0;u<A.length;u++)if(((S>>>u)&1)&&(A[u]&S))return false;return true}

function graphs(n){
 const edges=[];for(let u=0;u<n;u++)for(let v=u+1;v<n;v++)edges.push([u,v]);
 const out=[];for(let s=0;s<(1<<edges.length);s++){const A=Array(n).fill(0);for(let i=0;i<edges.length;i++)if((s>>>i)&1){const [u,v]=edges[i];A[u]|=1<<v;A[v]|=1<<u}let tf=true;for(const [u,v] of edges)if((A[u]&(1<<v))&&(A[u]&A[v])){tf=false;break}if(tf)out.push(A)}
 return out
}

function ranksDP(A){
 const rank=new Int16Array(1<<A.length);
 for(let s=1;s<rank.length;s++){const bit=s&-s,u=31-Math.clz32(bit),t=s^bit;rank[s]=Math.max(rank[t],1+rank[t&~A[u]])}
 return rank
}

function rankBrute(A,S){
 let best=0;
 for(let s=S;;s=(s-1)&S){if(pop(s)>best&&independent(A,s))best=pop(s);if(!s)break}
 return best
}

function graft(A,F,P){
 const n=A.length,q=F.length,B=A.concat(Array(q).fill(0));
 for(let i=0;i<q;i++){B[n+i]=(F[i]<<n)|P[i];for(let u=0;u<n;u++)if((P[i]>>>u)&1)B[u]|=1<<(n+i)}
 return B
}

function multiset(P,q,callback,chosen=[],i=0){
 if(chosen.length===q){callback(chosen);return}
 for(let j=i;j<P.length;j++){chosen.push(P[j]);multiset(P,q,callback,chosen,j);chosen.pop()}
}

function require(ok,why){if(!ok)throw Error(why)}

function audit(){
 const all=Array.from({length:7},(_,n)=>graphs(n));
 const gs=Array.from({length:4},(_,n)=>graphs(n));
 const result={scope:"Finite exact regression only, not a Ramsey proof. Formula method uses deletion-rank dynamic programming on old graph and gadget subsets; direct method constructs every graft and enumerates all independent sets.",graphs:0,grafts:0,independentGrafts:0,oversizedWitnessChecks:0,rankFormulaChecks:0,twoTypeCapacityChecks:0,strongestBlockerChecks:0,mixedPunctureChecks:0,rankEnvelopeSmall:{},passed:false};
 for(let a=0;a<=2;a++){let m=0;for(let n=0;n<=6;n++)if(all[n].some(A=>rankBrute(A,(1<<n)-1)<=a))m=n;result.rankEnvelopeSmall[a]=m;require(m<6,"small rank envelope not established")}
 for(let n=0;n<=6;n++)for(const A of all[n]){
  result.graphs++;
  const full=(1<<n)-1,R=ranksDP(A),alpha=R[full];
  require(alpha===rankBrute(A,full),"old rank discrepancy");
  const P=[];for(let s=0;s<=full;s++)if(independent(A,s))P.push(s);
  const qmax=n<=4?3:n===5?2:1;
  for(let q=0;q<=qmax;q++)multiset(P,q,Q=>{
   for(const F of gs[q]){
    let valid=true;
    for(let i=0;i<q;i++)for(let j=i+1;j<q;j++)if((F[i]&(1<<j))&&(Q[i]&Q[j]))valid=false;
    if(!valid)continue;
    const B=graft(A,F,Q);
    for(let i=0;i<B.length;i++)for(let j=i+1;j<B.length;j++)if(B[i]&(1<<j))require(!(B[i]&B[j]),"graft triangle");
    const actual=rankBrute(B,(1<<(n+q))-1);
    let formula=0, witness=false;
    for(let J=0;J<(1<<q);J++)if(independent(F,J)){
     let union=0;for(let i=0;i<q;i++)if((J>>>i)&1)union|=Q[i];
     const v=pop(J)+R[full&~union];formula=Math.max(formula,v);if(J&&v>alpha)witness=true;
    }
    require(formula===actual,"rank formula");result.grafts++;result.rankFormulaChecks++;
    require(witness===(actual>alpha),"oversized witness");result.oversizedWitnessChecks++;
    if(F.every(x=>x===0)){
     result.independentGrafts++;
     for(let a=0;a<=2;a++){
      const z=result.rankEnvelopeSmall[a]-n;
      if(z>=0&&z<=a&&q===z+1&&alpha<=a&&Q.every(p=>R[full&~p]<=a-z)){
       let union=0;for(const p of Q)union|=p;
       require(rankBrute(A,full&~union)===a-z,"strong blocker joint rank");
       result.strongestBlockerChecks++;
      }
     }
    }
   }
  });
  if(n<=5)for(let i=0;i<P.length;i++)for(let j=i;j<P.length;j++){
   const A1=P[i],A2=P[j];
   for(let a=alpha;a<=alpha+2;a++){
    const r=a-R[full&~A1],s=a-R[full&~A2],t=a-R[full&~(A1|A2)];
    let max=0;
    for(let x=0;x<=a;x++)for(let y=0;y<=a;y++){
     let value=alpha;
     if(x)value=Math.max(value,x+R[full&~A1]);
     if(y)value=Math.max(value,y+R[full&~A2]);
     if(x&&y)value=Math.max(value,x+y+R[full&~(A1|A2)]);
     if(value<=a)max=Math.max(max,x+y);
    }
    require(max===Math.min(r+s,t),"two-type optimum");result.twoTypeCapacityChecks++;
   }
  }
  if(alpha<=2&&n===result.rankEnvelopeSmall[alpha])for(const Z of P){
   const z=pop(Z),W=full&~Z;
   if(z===0)continue;
   const blockers=P.filter(T=>!(T&Z)&&R[W&~T]===alpha-z);
   for(let q=1;q<=z+1;q++)multiset(blockers,q,Q=>{
    for(let Y=Z;;Y=(Y-1)&Z){
     if(pop(Y)===z+1-q){
      let union=0;for(const T of Q)union|=T;for(let v=0;v<n;v++)if((Y>>>v)&1)union|=A[v]&W;
      require(rankBrute(A,W&~union)===alpha-z,"mixed puncture rank");
      result.mixedPunctureChecks++;
     }
     if(!Y)break
    }
   });
  }
 }
 result.passed=true;return result
}

console.log(JSON.stringify(audit(), null, 2));
