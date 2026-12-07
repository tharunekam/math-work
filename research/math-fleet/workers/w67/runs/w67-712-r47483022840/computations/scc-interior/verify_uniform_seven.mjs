function checkUniformSeven(){
 const sizes=[4,5,5,5,6,6,6],groups=sizes.flatMap((n,b)=>Array(n).fill(b)),selected=new Set();let squares=0;
 for(let a=0;a<37;a++)for(let j=groups[a]+1;j<7;j++)selected.add(`${groups[a]} ${a} ${j}`);
 for(let a=0;a<37;a++)for(let c=a+1;c<37;c++)if(groups[a]!==groups[c]){squares++;if(!selected.has(`${groups[a]} ${a} ${groups[c]}`)&&!selected.has(`${groups[c]} ${c} ${groups[a]}`))throw Error("square");}
 for(const s of selected){const [i,a,j]=s.split(" ").map(Number);if(i!==groups[a]||j===groups[a])throw Error("not a directed ABB path");}
 let D=0;for(let a=0;a<37;a++)D+=3*Math.max(0,19-3*6)**2;for(let i=0;i<7;i++)D+=3*Math.max(0,19-3*groups.filter(v=>v===i).length)**2;
 let M=27*selected.size;if(D!==411||M!==2754||3*D+2*M!==6741||19**3!==6859)throw Error("witness counts");return {vertices:[7,37],group_sizes:sizes,vertex_weight:3,threshold:19,alternating_squares:squares,selected_ABB_faces:selected.size,D,M,cost:3*D+2*M,target:19**3};}

console.log(JSON.stringify(checkUniformSeven(), null, 2));
