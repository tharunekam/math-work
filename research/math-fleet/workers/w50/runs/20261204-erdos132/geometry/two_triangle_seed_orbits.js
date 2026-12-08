function triangleSeedOrbits(){
 const sites=[0,1,2,3,4,5],m=n=>(n%3+3)%3,tags=[];for(const i of sites)for(let j=0;j<i;j++){for(let a=0;a<4;a++)for(let b=0;b<4;b++)tags.push(['pair',i,j,a,b]);for(const p of sites)for(let a=0;a<4;a++)tags.push(['axis',i,j,p,a]);}
 function images(tag){const list=new Set();for(const e of [1,-1])for(const swap of [0,1])for(let ca=0;ca<3;ca++)for(let cb=0;cb<3;cb++){
 const p=n=>3*((n>=3?1:0)^swap)+m(e*(n%3)+(n>=3?cb:ca)),h=k=>!k?0:1+m((swap?-1:1)*(e*(k-1)+cb-ca));let [kind,i,j,a,b]=tag;
 i=p(i);j=p(j);if(kind==='pair'){a=h(a);b=h(b);if(i<j){[i,j]=[j,i];[a,b]=[b,a];}}else{a=p(a);b=h(b);if(i<j)[i,j]=[j,i];}list.add([kind,i,j,a,b].join(','));}return list;}
 const seen=new Set(),groups=[];for(const t of tags){if(seen.has(t.join(',')))continue;const orb=images(t);for(const v of orb){if(seen.has(v))throw Error('overlapping orbit');seen.add(v);}groups.push({tag:t,members:orb.size});}if(seen.size!==600)throw Error('uncovered descriptors');return groups;
}
module.exports={triangleSeedOrbits};
