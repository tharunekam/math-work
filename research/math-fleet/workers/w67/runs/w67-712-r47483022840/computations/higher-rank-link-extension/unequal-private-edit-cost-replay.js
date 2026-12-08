// Exact finite regression for unequal-fibre private-witness transversal cost.
function run(){
let capacities=0, feasibilityChecks=0, costChecks=0, occupancyChecks=0, subcapacityChecks=0;
function patterns(t,m){
  let a=[],out=[];
  function rec(i,sum,height,last){
    if(i===t){if(sum===t&&height===0)out.push(a.slice());return}
    for(let v=0;v<=t-sum;v++){
      let h=height+v-1;if(h<0)continue;
      if(i+1-last>m || (i+1-last===m&&h!==0))continue;
      a.push(v);rec(i+1,sum+v,h,h===0?i+1:last);a.pop();
    }
  }rec(0,0,0,0);return out;
}
function brute(c,P){for(const p of P){occupancyChecks++;if(p.every((v,i)=>v<=c[i]))return true}return false}
function barrier(c,m,j){if(c[j]>0)return false;let s=0;for(let d=1;d<=Math.min(j,m-1);d++){s+=c[j-d];if(s>d)return false}return true}
function formula(N,m){let best=Infinity;for(let j=0;j<N.length;j++){let s=0,D=0;for(let d=1;d<=Math.min(j,m-1);d++){s+=N[j-d];D=Math.max(D,s-d)}best=Math.min(best,N[j]+D)}return best}
function vectors(t,lo,hi,f,a=[]){if(a.length===t){f(a);return}for(let v=lo;v<=hi;v++)vectors(t,lo,hi,f,[...a,v])}
for(let t=1;t<=6;t++)for(let m=2;m<=Math.max(2,t+1);m++){
 const P=patterns(t,m);
 vectors(t,0,3,c=>{capacities++;const x=brute(c,P),y=!c.some((_,j)=>barrier(c,m,j));feasibilityChecks++;if(x!==y)throw Error('barrier '+JSON.stringify({t,m,c,x,y}));});
 vectors(t,1,3,N=>{
   let best=Infinity;
   function rec(c,cost){if(cost>=best)return;if(c.length===t){subcapacityChecks++;if(!brute(c,P))best=cost;return}for(let v=N[c.length];v>=0;v--)rec([...c,v],cost+N[c.length]-v)}
   rec([],0);let f=formula(N,m);costChecks++;if(best!==f)throw Error('cost '+JSON.stringify({t,m,N,best,f}));
 });
}
return {status:'passed',scope:'exact finite regression, not Lean',capacities,feasibilityChecks,costChecks,occupancyChecks,subcapacityChecks};
}

if(typeof console!=='undefined') console.log(JSON.stringify(run(),null,2));
