function directedLowTen(W,e,mark){
 let rows=0, choices=0,labels=0;const levels=Array(5).fill(0);
 for(const w of W){const M=prepareLift(model(9,w));M.requirements=[[1,0,72-e]];split(M,0,4,(R,h)=>{rows++;for(let to=h;to<=4;to++){const st={degreeChoices:0,legal:0};lift(M,R,h,st,p=>{const q=restore(R,p,9);mark(ordinaryWord(10,q.rows,q.holes),to);},72,to,-99);choices+=st.degreeChoices;labels+=st.legal;levels[to]+=st.legal;}});}
 return {e,nine:W.length,rows,choices,labels,levels};
}