#define main originalProgram
#include "independent.cpp"
#undef main
// The 27 Bose points are an actual translated Steiner plane within the partial structure.
// Exercise the real search code after erasing some or all of its established signed variables.
int main(int argc,char** argv) {
    if(argc!=3)return 2;
    init();ifstream in(argv[1]);
    readlist(in);readlist(in);for(int r:readlist(in))nonshort.set(r);
    auto pairs=readlist(in);readlist(in);control=readlist(in);
    ifstream mf(argv[2],ios::binary);mask.assign(istreambuf_iterator<char>(mf),{});
    Table actual;actual.fill(-1);
    for(size_t i=0;i<pairs.size();i+=2)actual[pairs[i]]=pairs[i+1];
    allowed.reset();for(int x:control)allowed.set(x);
    if(allowed.count()!=27)return 3;
    for(int a:control)for(int b:control)if(a!=b){
        int d=pr[sub(a,b)],t=actual[d];
        if(t<0||!admissible(actual,d,t)||!allowed[sub(t,add(a,b))])return 4;
    }
    for(int mode=0;mode<3;mode++){
        initial=actual;
        for(int d=1;d<n;d++)if(actual[d]>=0){
            if(mode==2||((mode==1)&&actual[d]%3==1))initial[d]=-1;
        }
        makeCaches();arrowRule=false;overlapRule=true;
        Node st;st.D=initial;
        for(size_t i=0;i<control.size();i++)if((i+2)%3)point(st,control[i]);
        if(st.points.size()!=18)return 5;
        int depth=0;
        for(;;){
            vector<Group> g;int state=close(st,g);
            if(state<0)return 6;
            if(!state){if(st.has!=allowed)return 7;break;}
            // Follow the actual true option on an arbitrary currently unresolved direction.
            auto var=g.back();int d=var.first,t=actual[d];auto b=coarse(var);
            if(t<0||!admissible(st.D,d,t)||(b[t/64]>>(t%64)&1)==0)return 8;
            int extra=0;for(int a:var.second)extra+=!st.has[add(add(a,d),t)];
            if((int)st.points.size()+extra>27)return 9;
            assign(st.D,d,t);depth++;
        }
        cout<<"mode "<<mode<<" -> positive/27, "<<depth<<" actual signed assignments"<<endl;
    }
}
