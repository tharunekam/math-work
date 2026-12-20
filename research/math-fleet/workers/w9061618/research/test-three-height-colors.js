// Validate every hard-row edge, find three colors, and check the odd cycle
// using exact integer powers and integer floor division throughout.
const cycle=[2000000,2856295,4079211,5825715,8319980,11882158,16969475,24234914,34611032,49429659,70592844,100816995,143981541,205626880,293665518,419397680,598961755,855405742,610938644,436337995,311636607,222573729,158964203,113533695,81086809,57912944,41361957,29541090,21098518,15068755,10762244,7686493,5489764,3920840,2800300];
function check(x,m){if(!x)throw Error(m);}
const L=n=>Math.max(0,Math.floor(5*n/12)-1),D=n=>Math.max(0,Math.floor(5*n/12)-8);
const req=(X,Y)=>Math.max(0,2*(L(X)+L(Y))-X-D(X)),Q=(X,Y)=>Math.max(0,L(X)+L(Y)-Y-1);
const floorLogCube=n=>(BigInt(n)**3n).toString(2).length-1;
const col=n=>floorLogCube(n)%3;let active=0,hard=0,sharp=0;const edges=Array.from({length:3},()=>[0,0,0]);
const colors=Array.from({length:4097},(_,x)=>col(x));
for(let X=24;X<=4096;X++)for(let Y=12;Y<=X;Y++){
 if(Y+1>L(X)+L(Y))continue;active++;
 if(req(X,Y)===0)continue;hard++;
 check(108<=X&&72<=Y&&4*Y<=3*X&&2*X<=3*Y,'narrow volume ratio');
 if(2*X===3*Y)sharp++;
 check(colors[X]!==colors[Y],'monochromatic');edges[colors[X]][colors[Y]]++;
}
check(new Set(cycle).size===35,'cycle overlap');
let minQ=Infinity,minDeficit=Infinity;
for(let i=0;i<cycle.length;i++){
 const a=cycle[i],b=cycle[(i+1)%cycle.length],X=Math.max(a,b),Y=Math.min(a,b);
 check(Y+1<=L(X)+L(Y)&&req(X,Y)>0&&col(X)!==col(Y),'cycle edge');
 minQ=Math.min(minQ,Q(X,Y));minDeficit=Math.min(minDeficit,req(X,Y));
}
for(const start of [0,1]){
 let color=start;for(let i=0;i<cycle.length;i++)color=1-color;
 check(color!==start,'binary odd cycle');
}
check(minQ===121&&minDeficit===497,'sharp recorded minima');
console.log(JSON.stringify({active_rows:active,positive_deficit_rows:hard,sharp_upper_ratio_rows:sharp,three_color_edge_counts:edges,cycle_length:cycle.length,minimum_cycle_quotient_bits:minQ,minimum_cycle_deficit:minDeficit,cycle}));