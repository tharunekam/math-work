function selectedOverlapReplay(source,mixed,prior,prev,local,baseline){
function patch(a,b){if(!source.includes(a))throw Error("missing patch "+a);source=source.replace(a,b)}
patch("nn=new Map(),child=[];","nn=new Map(),child=[],removed=[],rev=new Map();");
patch('nn.set(j,(nn.get(j)||0n)+weight)}return}', 'nn.set(j,(nn.get(j)||0n)+weight);let key=removed.slice().sort((a,b)=>a-b).join(",");if(!rev.has(j))rev.set(j,new Map());let m=rev.get(j);m.set(key,(m.get(key)||0n)+weight)}return}');
patch("let len=child.length;if(b>x)for(let u=0;u<z;u++)child.push(b-x);alloc(x-1,remain-z,rest-z*x,mul*choose(remain,z));child.length=len","let len=child.length,rl=removed.length;if(b>x)for(let u=0;u<z;u++)child.push(b-x);else for(let u=0;u<z;u++)removed.push(b);alloc(x-1,remain-z,rest-z*x,mul*choose(remain,z));child.length=len;removed.length=rl");
patch("let pref=S;\n   for(let {j,n,L} of terms)","let pref=S,lowerPref=S,before=[];\n   for(let {j,n,L} of terms)");
patch("inc[j].push({n,L,pref})","inc[j].push({n,L,pref,lowerPref,before:before.slice(),par:a,o,rev:rev.get(j)})");
patch("pref=ceil(pref*powZ(j,n,true),S)}","pref=ceil(pref*powZ(j,n,true),S);lowerPref=lowerPref*powZ(j,n,false)/S;before.push(j)}");
patch("let fiveWins=0,","let pairGroups=0,pairCount=0n,pairEvals=0,positivePairEvals=0,pairWins=0,intersectionCache=new Map();\n function intersectionCounts(w){let key=w.join(',');if(intersectionCache.has(key))return intersectionCache.get(key);let m=new Map(),c=[];function rec(i,left){if(i===w.length){if(!left){let jj=map.get(c.slice().sort((a,b)=>a-b).join(','));if(jj===undefined)throw Error('intersection child');m.set(jj,(m.get(jj)||0)+1)}return}for(let x=0;x<=Math.min(left,w[i]);x++){if(x<w[i])c.push(w[i]-x);rec(i+1,left-x);if(x<w[i])c.pop()}}rec(0,w.reduce((a,b)=>a+b,0)-r);intersectionCache.set(key,m);return m}\n let fiveWins=0,");
patch("if(survival(S)<=surv[j])continue;","if(survival(S)<=surv[j])continue;\n const m=q-cs[j].a.length;\n for(let rec of inc[j]){rec.pairGroups=[];if(m<2)continue;let assigned=0n,by=new Map();for(let [key,weight] of rec.rev){let emp=key?key.split(',').map(Number):[],L=rec.o*weight/cs[j].o;if(rec.o*weight%cs[j].o)throw Error('profile divisibility');assigned+=L;let counts=new Map([[0,m-emp.length]]);for(let b of emp)counts.set(b,(counts.get(b)||0)+1);let vals=[...counts.keys()].sort((a,b)=>a-b);for(let i=0;i<vals.length;i++)for(let h=i+1;h<vals.length;h++){let a=vals[i],b=vals[h],num=L*BigInt(counts.get(a))*BigInt(counts.get(b)),den=BigInt(m)*BigInt(m-1);if(num%den)throw Error('pair divisibility');let pairs=num/den;if(!pairs)continue;let k=a+','+b;by.set(k,(by.get(k)||0n)+pairs)}}if(assigned!==rec.L)throw Error('profile total');let total=0n;for(let [key,pairs] of by){total+=pairs;let [a,b]=key.split(',').map(Number),w=rec.par.slice(),idx=w.indexOf(b);if(idx<0)throw Error('bad intersection');if(a)w[idx]=a;else w.splice(idx,1);w.sort((a,b)=>a-b);let cnt=intersectionCounts(w),fixed=0n;for(let h of rec.before)if(cnt.get(h)&&p[h]>fixed)fixed=p[h];let same=(cnt.get(j)||0)>=2;if(!same&&!fixed)continue;rec.pairGroups.push({pairs,fixed:S*fixed/P,same});pairCount+=pairs;pairGroups++}if(2n*total>rec.L)throw Error('pair total')}\n function pairAdd(t0,t1){let pp=S-z[j],v=S-ceil(pp*t1,S),same=pp*t0/S,add=0n;for(let rec of inc[j])if(rec.pairGroups.length){let R=rec.lowerPref*power(v,BigInt(rec.n-1),false)/S;for(let g of rec.pairGroups){let s=g.same&&same>g.fixed?same:g.fixed;let a=g.pairs*R*R*s/(S*S);add+=a;pairEvals++;if(a)positivePairEvals++}}return add}");
patch("return [prod,paired,enhanced>paired?enhanced:paired];","let best=enhanced>paired?enhanced:paired;if(prod>best)best=prod;let improved=best*(S+pairAdd(t0,t1))/S;if(improved>S)throw Error('overlap above one');if(improved>best)pairWins++;return [prod,paired,improved];");
patch("positiveCurvatures,changedTypes});","positiveCurvatures,changedTypes,pairGroups,pairCount:String(pairCount),pairEvals,positivePairEvals,pairWins});");
return new Function(mixed+"\nreturn mixedThirdReplay;")()(source,prior,prev,local,baseline)
}

function overlapRegression(){
let words=0,profileChecks=0,intersectionChecks=0,gainChecks=0,strict=0;
for(let m=2;m<=8;m++){
 let obs=new Map();
 for(let u=0;u<3**m;u++){let x=u,w=[],c=[0,0,0];for(let i=0;i<m;i++){let a=x%3;x=Math.floor(x/3);w.push(a);c[a]++}
 let key=c.join(","),o=obs.get(key)||{c,L:0n,pairs:new Map()};o.L++;words++;
 if(w[0]<w[1]){let a=w[0],b=w[1],k=a+","+b;o.pairs.set(k,(o.pairs.get(k)||0n)+1n);let v=w.slice();v[0]=b;v[1]=a;let inter=w.map((z,i)=>Math.min(z,v[i])).sort().join(",");let expected=w.slice();expected[1]=a;expected.sort();if(inter!==expected.join(","))throw Error("intersection");intersectionChecks++}
 obs.set(key,o)
 }
 for(let o of obs.values())for(let a=0;a<3;a++)for(let b=a+1;b<3;b++){let n=o.L*BigInt(o.c[a])*BigInt(o.c[b]),d=BigInt(m*(m-1));if(n%d||n/d!==(o.pairs.get(a+","+b)||0n))throw Error("pair count");profileChecks++}
}
for(let d=1n;d<=20n;d++)for(let c=0n;c<=d;c++)for(let z=c;z<=d;z++)for(let b=0n;b<=d;b++){let R=c*b,den=d*d;let delta=c*(d-c)*b*b;let lhs=(den-R)**2n*(d**5n+R*R*(d-z)),rhs=((den-R)**2n+delta)*d**5n;if(lhs>rhs)throw Error("relative overlap bound");if(lhs<rhs)strict++;gainChecks++}
return {words,profileChecks,intersectionChecks,gainChecks,strict}
}

// Invoke selectedOverlapReplay(baseSource,mixedSource,prior,prev,local,baseline) on pinned inputs; parse last JSON fence of each Markdown input.
