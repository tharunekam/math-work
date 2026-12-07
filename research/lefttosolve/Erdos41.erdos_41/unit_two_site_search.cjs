'use strict';
function insertionVector(old,cap){
  const p=[],t=[],pc=new Uint16Array(2*cap+1),tc=new Uint16Array(3*cap+1),scores=new Uint32Array(cap+1);let fixed=0;
  for(let i=0;i<old.length;i++)for(let j=i;j<old.length;j++){let z=old[i]+old[j];p.push(z);fixed+=pc[z]++;
    for(let k=j;k<old.length;k++){let v=z+old[k];t.push(v);fixed+=tc[v]++;}}
  scores.fill(fixed);
  for(const z of p){for(const v of t){const x=v-z;if(x>=0&&x<=cap)scores[x]++;}
    for(const v of old){const x=z-v;if(x>=0&&x<=cap)scores[x]++;}
    if(z%2===0&&z/2<=cap)scores[z/2]++;}
  for(const v of t){for(const z of old){let d=v-z;if(d>=0&&d%2===0&&d/2<=cap)scores[d/2]++;}
    if(v%3===0&&v/3<=cap)scores[v/3]++;}
  for(const x of old)scores[x]++;
  return scores;
}
function twoSites(old,threshold){
  const {audit}=require('./unit21_neighborhood_audit.cjs');
  const target=old.length+2,cap=target**3;
  if(old.length<2||old[0]!==0||old.some((x,i)=>i&&x<=old[i-1]))throw Error('invalid 19-site base');
  let scores=insertionVector(old,cap),orig=new Set(old),accepted=0,tested=0,best=Infinity,winners=[],unit20=[];
  // Only candidates whose existing collisions can fit the target need go on to the second site.
  for(let x=1;x<=cap;x++){if(orig.has(x)||scores[x]>threshold)continue;
    let a=[...old,x].sort((a,b)=>a-b);if(a.some((v,j)=>v>(j+2)**3))continue;accepted++;
    if(!scores[x]&&!a.some((v,j)=>v>(j+1)**3))unit20.push(a);
    let col=insertionVector(a,cap),A=new Set(a),k=0;
    for(let y=1;y<=cap;y++){while(k<a.length&&a[k]<y)k++;if(y<=x||A.has(y)||y>(k+1)**3)continue;
      let fit=true;for(let j=0;j<a.length;j++)if(a[j]>(j+1+(j>=k?1:0))**3){fit=false;break;}if(!fit)continue;tested++;
      let cost=col[y];if(cost<best){best=cost;winners=[];}if(cost===best&&winners.length<20){let row=a.slice(0,k).concat(y,a.slice(k));if(audit(row).energy!==cost)throw Error('collision score');winners.push({x,y,row});}}
  }
  return {old,threshold,acceptedFirstSites:accepted,feasibleOrderedPairsTested:tested,bestAmongSurvivors:best===Infinity?null:best,winners,unit20};
}
if(typeof module!=='undefined'&&require.main===module){let [t,row]=process.argv.slice(2);console.log(JSON.stringify(twoSites(row.split(',').map(Number),+t),null,2));}
if(typeof module!=='undefined')module.exports={insertionVector,twoSites};