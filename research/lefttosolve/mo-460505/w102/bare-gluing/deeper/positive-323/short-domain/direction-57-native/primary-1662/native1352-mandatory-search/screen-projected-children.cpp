#define W102_NATIVE_CLASS_PROJECTION
#include "native-class-signed.cpp"
int main(int argc,char** argv){
  if(argc!=3){cerr<<"usage: screen-projected-children DATA_DIR REQUESTS\n";return 2;}
  Ground g(argv[1]);ifstream todo(argv[2]);int m,id,c,r;
  while(todo>>m>>id>>c>>r){
    if(m==7||c==7||c==m)throw runtime_error("distinct required marks");
    SignedInstance q(g,vector<pair<int,int>>{{m,id},{c,r}});q.run();
    ostringstream result;auto old=cout.rdbuf(result.rdbuf());q.emit(c,r);cout.rdbuf(old);
    auto data=result.str();while(!data.empty()&&(data.back()=='\n'||data.back()=='\r'))data.pop_back();
    cout<<"{\"parent\":["<<m<<','<<id<<"],\"case\":"<<data<<"}\n";cout.flush();
  }
}
