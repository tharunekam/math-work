function integerCoverReplay(word,computeTree=true) {
  const caps=new Map([[4,3],[7,5],[12,8],[14,9],[16,10],[18,11],[20,12],[22,13],[24,14],[26,15],[29,17]]);
  const yes=new Uint8Array(90),no=new Uint8Array(90);
  for(let i=0;i<45;i++){yes[i]=Math.floor(word/2**i)%2;no[i]=1-yes[i];}
  const counts={states:0,splits:0,duals:0,windows:0,maxDepth:0,minMargin:Infinity};
  function blocker(i) {
    for(let d=Math.floor(i/3);d>=1;d--)if(yes[i-d]&&yes[i-2*d]&&yes[i-3*d])return [i-3*d,d,4,3];
    return null;
  }
  function makePlan() {
    const tails=new Array(91);tails[90]={price:0,windows:[]};let first=null,totalYes=0;
    for(let i=89;i>=45;i--) {
      totalYes+=yes[i];
      const b=blocker(i),tail=tails[i+1];
      let price=tail.price,windows=tail.windows;
      if(!yes[i]&&!no[i]) {
        if(b!==null)windows=[b,...windows];else{price++;first=i;}
      }
      for(const [width,cap] of caps)if(i+width<=90) {
        let used=0;for(let j=0;j<width;j++)used+=yes[i+j];
        const other=tails[i+width],cost=Math.max(0,cap-used)+other.price;
        if(cost<price){price=cost;windows=[[i,1,width,cap],...other.windows];}
      }
      tails[i]={price,windows};
    }
    return {bound:totalYes+tails[45].price,windows:tails[45].windows,first};
  }
  function visit(depth) {
    counts.states++;counts.maxDepth=Math.max(counts.maxDepth,depth);
    const plan=makePlan();
    if(plan.bound>17) {
      if(!computeTree)return false;
      if(plan.first===null||depth>=45)throw Error("insufficient completion bound");
      const i=plan.first;counts.splits++;
      yes[i]=1;visit(depth+1);yes[i]=0;
      no[i]=1;visit(depth+1);no[i]=0;
    }else{
      const coeff=new Int16Array(90);let cost=0;
      for(const [a,d,k,b] of plan.windows){
        if(caps.get(k)!==b||d<=0||a<0||a+(k-1)*d>=90)throw Error("inadmissible plan window");
        cost+=b;for(let t=0;t<k;t++)coeff[a+t*d]++;
      }
      let rhs=41;
      for(let j=0;j<90;j++) {
        if(!no[j]&&coeff[j]===0)cost++;
        if(yes[j]&&coeff[j]>1)rhs+=coeff[j]-1;
      }
      if(cost>=rhs)throw Error("original affine check failed: "+word);
      counts.minMargin=Math.min(counts.minMargin,rhs-cost);
      counts.duals++;counts.windows+=plan.windows.length;
    }
    return true;
  }
  const passed=visit(0);return {word,passed,...counts};
}

module.exports = { integerCoverReplay };
