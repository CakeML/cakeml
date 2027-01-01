(*
  Code generator for Scheme to CakeML compiler
*)
Theory scheme_to_cake
Ancestors
  ast mlint scheme_ast semanticPrimitives namespace
Libs
  preamble

Definition lit_to_ml_val_def:
  lit_to_ml_val (LitPrim p) = Con (SOME $ Short «Prim») [case p of
  | SAdd => Con (SOME $ Short «SAdd») []
  | SMul => Con (SOME $ Short «SMul») []
  | SMinus => Con (SOME $ Short «SMinus») []
  | SEqv => Con (SOME $ Short «SEqv») []
  | CallCC => Con (SOME $ Short «CallCC») []
  | Cons => Con (SOME $ Short «Cons») []
  | Car => Con (SOME $ Short «Car») []
  | Cdr => Con (SOME $ Short «Cdr») []
  | IsNull => Con (SOME $ Short «IsNull») []
  | IsPair => Con (SOME $ Short «IsPair») []] ∧
  lit_to_ml_val (LitNum n) = Con (SOME $ Short «SNum») [Lit $ IntLit n] ∧
  lit_to_ml_val (LitBool b) = Con (SOME $ Short «SBool») [Con (SOME $ Short
    if b then «True» else «False») []] ∧
  lit_to_ml_val LitNull = Con (SOME $ Short «Null») []
End

Definition cons_list_def:
  cons_list [] = Con (SOME $ Short «[]») [] ∧
  cons_list (x::xs) = Con (SOME $ Short «::») [x; cons_list xs]
End

Definition proc_ml_def:
  proc_ml [] NONE ce = Mat (Var (Short «ts»)) [
        (Pcon (SOME $ Short «[]») [], NONE, ce);
        (Pany, NONE,
          Con (SOME $ Short «Ex») [Lit $ StrLit «Wrong number of arguments»])
    ] ∧
  proc_ml [] (SOME x) ce = Let (SOME $ «var» ^ x)
      (App Opref [Con (SOME $ Short «Some») [
        App Opapp [Var (Short «allocate_list»); Var (Short «ts»)]]])
      ce ∧
  proc_ml (x::xs) xp ce = (let
    inner = proc_ml xs xp ce
  in
    Mat (Var (Short «ts»)) [
        (Pcon (SOME $ Short «[]») [], NONE,
          Con (SOME $ Short «Ex») [Lit $ StrLit «Wrong number of arguments»]);
        (Pcon (SOME $ Short «::») [Pvar «t»; Pvar «ts»], NONE,
          Let (SOME $ «var» ^ x)
            (App Opref [Con (SOME $ Short «Some») [Var (Short «t»)]])
            inner)
    ])
End

Definition letpreinit_ml_def:
  letpreinit_ml [] inner = inner ∧
  letpreinit_ml (x::xs) inner = Let (SOME $ «var» ^ x)
      (App Opref [Con (SOME $ Short «None») []]) (letpreinit_ml xs inner)
End

Definition refunc_set_def:
  refunc_set t k x = Let NONE (App Opassign [Var (Short $ «var» ^ x);
              Con (SOME $ Short «Some») [t]]) $
                (App Opapp [Var (Short k); Con (SOME $ Short «Wrong») [Lit $ StrLit «Unspecified»]])
End

Definition letinit_ml_def:
  letinit_ml [] inner = inner ∧
  letinit_ml ((x,t)::xts) inner = Let NONE
    (App Opassign [Var (Short $ «var» ^ x);
      Con (SOME $ Short «Some») [t]]) $
    letinit_ml xts inner
End

Definition cps_transform_def:
  cps_transform (Lit v) k = (let
    mlv = lit_to_ml_val v
  in
    App Opapp [Var (Short k); mlv]) ∧

  cps_transform (Cond c t f) k =
    Let (SOME «k») (Fun «t» $ Mat (Var (Short «t»)) [
      (Pcon (SOME $ Short «SBool») [Pcon (SOME $ Short «False») []], NONE, cps_transform f k);
      (Pany, NONE, cps_transform t k)
    ]) $ cps_transform c «k» ∧

  cps_transform (Apply fn args) k =
    Let (SOME «k») (Fun «t» $ cps_transform_app (Var (Short «t»)) [] args k) $ cps_transform fn «k» ∧

  cps_transform (Ident x) k = Mat (App Opderef [Var (Short $ «var» ^ x)]) [
      (Pcon (SOME $ Short «None») [], NONE,
        Con (SOME $ Short «Ex») [Lit $ StrLit «Letrec variable touched»]);
      (Pcon (SOME $ Short «Some») [Pvar «t»], NONE,
        App Opapp [Var (Short k); Var (Short «t»)])] ∧

  cps_transform (Lambda xs xp e) k =
      App Opapp [Var (Short k); Con (SOME $ Short «Proc») [Fun «k» $ Fun «ts» $ proc_ml xs xp $ cps_transform e «k»]] ∧

  cps_transform (Begin es e) k = cps_transform_seq k es e ∧

  cps_transform (Set x e) k =
    Let (SOME «k») (Fun «t» $ refunc_set (Var (Short «t»)) k x) $ cps_transform e «k» ∧

  cps_transform (Letrec bs e) k = letpreinit_ml (MAP FST bs) $ cps_transform_letinit [] bs e k ∧

  cps_transform (Letrecstar bs e) k =
    letpreinit_ml (MAP FST bs) $ cps_transform (Begin (MAP (UNCURRY Set) bs) e) k ∧


  cps_transform_app tfn ts (e::es) k = (let
    t = «t» ^ toString (LENGTH ts);
    inner = cps_transform_app tfn (Var (Short t)::ts) es k
  in
    Let (SOME «k») (Fun t inner) $ cps_transform e «k») ∧

  cps_transform_app tfn ts [] k = App Opapp [
      App Opapp [App Opapp [Var (Short «app»); (Var (Short k))]; tfn];
      cons_list (REVERSE ts)] ∧


  cps_transform_letinit xts [] e k = letinit_ml xts $ cps_transform e k ∧

  cps_transform_letinit xts ((x, e')::bs) e k = (let
    t = «t» ^ toString (LENGTH xts);
    inner = cps_transform_letinit ((x, Var (Short t))::xts) bs e k
  in
    Let (SOME «k») (Fun t inner) $ cps_transform e' «k») ∧


  cps_transform_seq k [] e = cps_transform e k ∧

  cps_transform_seq k (e'::es) e =
     Let (SOME «k») (Fun «_» $ cps_transform_seq k es e) $ cps_transform e' «k»
Termination
  WF_REL_TAC ‘inv_image ($< LEX $<) (λ x . case x of
    | INL(e,_) => (exp_size e, case e of Letrecstar _ _ => 1 | _ => 0)
    | INR(INL(_,_,es,_)) => (list_size exp_size es, 2n)
    | INR(INR(INL(_,bs,e,_))) => (list_size (pair_size mlstring_size exp_size) bs + exp_size e, 2)
    | INR(INR(INR(_,es,e))) => (list_size exp_size es + exp_size e, 2))’
  >> rpt conj_tac
  >> simp[exp_size_def]
  >> rpt (Cases >> simp[] >> NO_TAC)
  >> Induct
  >> simp[exp_size_def]
  >> PairCases
  >> simp[exp_size_def]
End

Definition compile_scheme_prog_def:
  compile_scheme_prog p = Let (SOME $ «k») (Fun «t» $ Var (Short «t»)) $ cps_transform p «k»
End

Definition cake_print_def:
  cake_print e =
    (* val _ = print e; *)
    [Dlet NoLocs Pany (App Opapp [Var (Short «print»); e])]
End

Definition scheme_basis_types_def:
  scheme_basis_types = [
    Dtype NoLocs [([«'a»],«option», [(«None»,[]); («Some»,[Atvar «'a»])])];
    Dtype NoLocs [
      ([], «sprim», [
        («SAdd», []);
        («SMul», []);
        («SMinus», []);
        («SEqv», []);
        («CallCC», []);
        («Cons», []);
        («Car», []);
        («Cdr», []);
        («IsNull», []);
        («IsPair», [])
      ])];
    Dtype NoLocs [
      ([], «sval», [
        («SNum», [Atapp [] (Short «int»)]);
        («SBool», [Atapp [] (Short «bool»)]);
        («Prim», [Atapp [] (Short «sprim»)]);
        («Null», []);
        («PairP», [Atapp [] (Short «sval»)]);
        («Wrong», [Atapp [] (Short «string»)]);
        («Ex», [Atapp [] (Short «string»)]);
        («Proc», [Atfun
                   (Atfun
                     (Atapp [] (Short «sval»))
                     (Atapp [] (Short «sval»)))
                   (Atfun
                     (Atapp [Atapp [] (Short «sval»)] (Short «list»))
                     (Atapp [] (Short «sval»)))]);
        («Throw», [Atfun
                    (Atapp [] (Short «sval»))
                    (Atapp [] (Short «sval»))]);
      ])
    ]
  ]
End

Definition scheme_basis_def:
  scheme_basis = [
    Dletrec NoLocs [
      («sadd», «k», Fun «n» $ Fun «ts» $ Mat (Var (Short «ts»)) [
        (Pcon (SOME $ Short «[]») [], NONE,
          App Opapp [Var (Short «k»); Con (SOME $ Short «SNum») [Var (Short «n»)]]);
        (Pcon (SOME $ Short «::») [Pvar «t»; Pvar «ts'»], NONE,
          Mat (Var (Short «t»)) [
            (Pcon (SOME $ Short «SNum») [Pvar «tn»], NONE,
              App Opapp [
                App Opapp [
                  App Opapp [Var (Short «sadd»); Var (Short «k»)];
                  App (Arith Add IntT) [Var (Short «n»); Var (Short «tn»)]
                ];
                Var (Short «ts'»)
              ]);
            (Pany, NONE,
              Con (SOME $ Short «Ex») [Lit $ StrLit «Arith-op applied to non-number»])
          ])
      ])
    ];

    Dletrec NoLocs [
      («smul», «k», Fun «n» $ Fun «ts» $ Mat (Var (Short «ts»)) [
        (Pcon (SOME $ Short «[]») [], NONE,
          App Opapp [Var (Short «k»); Con (SOME $ Short «SNum») [Var (Short «n»)]]);
        (Pcon (SOME $ Short «::») [Pvar «t»; Pvar «ts'»], NONE,
          Mat (Var (Short «t»)) [
            (Pcon (SOME $ Short «SNum») [Pvar «tn»], NONE,
              App Opapp [
                App Opapp [
                  App Opapp [Var (Short «smul»); Var (Short «k»)];
                  App (Arith Mul IntT) [Var (Short «n»); Var (Short «tn»)]
                ];
                Var (Short «ts'»)
              ]);
            (Pany, NONE,
              Con (SOME $ Short «Ex») [Lit $ StrLit «Arith-op applied to non-number»])
          ])
      ])
    ];

    Dlet NoLocs (Pvar «sminus») $ Fun «k» $ Fun «ts» $
      Mat (Var (Short «ts»)) [
        (Pcon (SOME $ Short «[]») [], NONE,
          Con (SOME $ Short «Ex») [Lit $ StrLit «Arity mismatch»]);
        (Pcon (SOME $ Short «::») [Pvar «t»; Pvar «ts'»], NONE,
          Mat (Var (Short «t»)) [
            (Pcon (SOME $ Short «SNum») [Pvar «n»], NONE,
              Mat (Var (Short «ts'»)) [
                (Pcon (SOME $ Short «[]») [], NONE,
                  App Opapp [Var (Short «k»); Con (SOME $ Short «SNum») [
                    App (Arith Sub IntT) [Lit $ IntLit 0; Var (Short «n»)]]]);
                (Pany, NONE, App Opapp [App Opapp [App Opapp [Var (Short «sadd»);
                  Fun «t» $ Mat (Var (Short «t»)) [
                    (Pcon (SOME $ Short «SNum») [Pvar «m»], NONE,
                      App Opapp [Var (Short «k»); Con (SOME $ Short «SNum») [
                        App (Arith Sub IntT) [Var (Short «n»); Var (Short «m»)]]]);
                    (Pany, NONE,
                      App Opapp [Var (Short «k»); Var (Short «t»)])
                  ]];
                  Lit $ IntLit 0]; Var (Short «ts'»)])
              ]);
            (Pany, NONE,
              Con (SOME $ Short «Ex») [Lit $ StrLit «Arith-op applied to non-number»])
          ])
      ];

    Dlet NoLocs (Pvar «seqv») $ Fun «k» $ Fun «ts» $
      Mat (Var (Short «ts»)) [
        (Pcon (SOME $ Short «[]») [], NONE,
          Con (SOME $ Short «Ex») [Lit $ StrLit «Arity mismatch»]);
        (Pcon (SOME $ Short «::») [Pvar «t1»; Pvar «ts'»], NONE,
          Mat (Var (Short «ts'»)) [
            (Pcon (SOME $ Short «[]») [], NONE,
              Con (SOME $ Short «Ex») [Lit $ StrLit «Arity mismatch»]);
            (Pcon (SOME $ Short «::») [Pvar «t2»; Pvar «ts''»], NONE,
              Mat (Var (Short «ts''»)) [
                (Pcon (SOME $ Short «[]») [], NONE,
                  Mat (Var (Short «t1»)) [
                    (Pcon (SOME $ Short «SNum») [Pvar «n»], NONE,
                      Mat (Var (Short «t2»)) [
                        (Pcon (SOME $ Short «SNum») [Pvar «m»], NONE,
                          App Opapp [Var (Short «k»); Con (SOME $ Short «SBool») [App Equality [Var (Short «n»); Var (Short «m»)]]]);
                        (Pany, NONE,
                          App Opapp [Var (Short «k»); Con (SOME $ Short «SBool») [Con (SOME $ Short «False») []]])
                      ]);
                    (Pcon (SOME $ Short «SBool») [Pvar «b»], NONE,
                      Mat (Var (Short «t2»)) [
                        (Pcon (SOME $ Short «SBool») [Pvar «b'»], NONE,
                          App Opapp [Var (Short «k»); Con (SOME $ Short «SBool») [App Equality [Var (Short «b»); Var (Short «b'»)]]]);
                        (Pany, NONE,
                          App Opapp [Var (Short «k»); Con (SOME $ Short «SBool») [Con (SOME $ Short «False») []]])
                      ]);
                    (Pany, NONE,
                      App Opapp [Var (Short «k»); Con (SOME $ Short «SBool») [Con (SOME $ Short «False») []]])
                  ]);
                (Pany, NONE,
                  Con (SOME $ Short «Ex») [Lit $ StrLit «Arity mismatch»])
              ])
          ])
      ];

    Dlet NoLocs (Pvar «cons») $ Fun «k» $ Fun «ts» $
      Mat (Var (Short «ts»)) [
        (Pcon (SOME $ Short «[]») [], NONE,
          Con (SOME $ Short «Ex») [Lit $ StrLit «Arity mismatch»]);
        (Pcon (SOME $ Short «::») [Pvar «t1»; Pvar «ts'»], NONE,
          Mat (Var (Short «ts'»)) [
            (Pcon (SOME $ Short «[]») [], NONE,
              Con (SOME $ Short «Ex») [Lit $ StrLit «Arity mismatch»]);
            (Pcon (SOME $ Short «::») [Pvar «t2»; Pvar «ts''»], NONE,
              Mat (Var (Short «ts''»)) [
                (Pcon (SOME $ Short «[]») [], NONE,
                  (*non-trivial value is let-bound*)
                  Let (SOME «t») (Con (SOME $ Short «PairP») [
                      App AallocFixed [Var (Short «t1»); Var (Short «t2»)]]) $
                    App Opapp [Var (Short «k»); Var (Short «t»)]);
                (Pany, NONE,
                  Con (SOME $ Short «Ex») [Lit $ StrLit «Arity mismatch»])
              ])
          ])
      ];

    Dlet NoLocs (Pvar «car») $ Fun «k» $ Fun «ts» $
      Mat (Var (Short «ts»)) [
        (Pcon (SOME $ Short «[]») [], NONE,
          Con (SOME $ Short «Ex») [Lit $ StrLit «Arity mismatch»]);
        (Pcon (SOME $ Short «::») [Pvar «t»; Pvar «ts'»], NONE,
          Mat (Var (Short «ts'»)) [
            (Pcon (SOME $ Short «[]») [], NONE,
              Mat (Var (Short «t»)) [
                (Pcon (SOME $ Short «PairP») [Pvar «pp»], NONE,
                  (*non-trivial value is let-bound*)
                  Let (SOME «t») (App Asub [Var (Short «pp»); Lit (IntLit 0)]) $
                    App Opapp [Var (Short «k»); Var (Short «t»)]);
                (Pany, NONE,
                  Con (SOME $ Short «Ex») [Lit $ StrLit «Can't take car of non-pair»])
              ]);
            (Pany, NONE,
              Con (SOME $ Short «Ex») [Lit $ StrLit «Arity mismatch»]);
          ])
      ];

    Dlet NoLocs (Pvar «cdr») $ Fun «k» $ Fun «ts» $
      Mat (Var (Short «ts»)) [
        (Pcon (SOME $ Short «[]») [], NONE,
          Con (SOME $ Short «Ex») [Lit $ StrLit «Arity mismatch»]);
        (Pcon (SOME $ Short «::») [Pvar «t»; Pvar «ts'»], NONE,
          Mat (Var (Short «ts'»)) [
            (Pcon (SOME $ Short «[]») [], NONE,
              Mat (Var (Short «t»)) [
                (Pcon (SOME $ Short «PairP») [Pvar «pp»], NONE,
                  (*non-trivial value is let-bound*)
                  Let (SOME «t») (App Asub [Var (Short «pp»); Lit (IntLit 1)]) $
                    App Opapp [Var (Short «k»); Var (Short «t»)]);
                (Pany, NONE,
                  Con (SOME $ Short «Ex») [Lit $ StrLit «Can't take cdr of non-pair»])
              ]);
            (Pany, NONE,
              Con (SOME $ Short «Ex») [Lit $ StrLit «Arity mismatch»]);
          ])
      ];

    Dlet NoLocs (Pvar «isnull») $ Fun «k» $ Fun «ts» $
      Mat (Var (Short «ts»)) [
        (Pcon (SOME $ Short «[]») [], NONE,
          Con (SOME $ Short «Ex») [Lit $ StrLit «Arity mismatch»]);
        (Pcon (SOME $ Short «::») [Pvar «t»; Pvar «ts'»], NONE,
          Mat (Var (Short «ts'»)) [
            (Pcon (SOME $ Short «[]») [], NONE,
              Mat (Var (Short «t»)) [
                (Pcon (SOME $ Short «Null») [], NONE,
                  App Opapp [Var (Short «k»); Con (SOME $ Short «SBool») [Con (SOME $ Short «True») []]]);
                (Pany, NONE,
                  App Opapp [Var (Short «k»); Con (SOME $ Short «SBool») [Con (SOME $ Short «False») []]])
              ]);
            (Pany, NONE,
              Con (SOME $ Short «Ex») [Lit $ StrLit «Arity mismatch»]);
          ])
      ];

    Dlet NoLocs (Pvar «ispair») $ Fun «k» $ Fun «ts» $
      Mat (Var (Short «ts»)) [
        (Pcon (SOME $ Short «[]») [], NONE,
          Con (SOME $ Short «Ex») [Lit $ StrLit «Arity mismatch»]);
        (Pcon (SOME $ Short «::») [Pvar «t»; Pvar «ts'»], NONE,
          Mat (Var (Short «ts'»)) [
            (Pcon (SOME $ Short «[]») [], NONE,
              Mat (Var (Short «t»)) [
                (Pcon (SOME $ Short «PairP») [Pany], NONE,
                  App Opapp [Var (Short «k»); Con (SOME $ Short «SBool») [Con (SOME $ Short «True») []]]);
                (Pany, NONE,
                  App Opapp [Var (Short «k»); Con (SOME $ Short «SBool») [Con (SOME $ Short «False») []]])
              ]);
            (Pany, NONE,
              Con (SOME $ Short «Ex») [Lit $ StrLit «Arity mismatch»]);
          ])
      ];

    Dlet NoLocs (Pvar «throw») $ Fun «k» $ Fun «ts» $
      Mat (Var (Short «ts»)) [
        (Pcon (SOME $ Short «[]») [], NONE,
          Con (SOME $ Short «Ex») [Lit $ StrLit «Arity mismatch»]);
        (Pcon (SOME $ Short «::») [Pvar «t»; Pvar «ts'»], NONE,
          Mat (Var (Short «ts'»)) [
            (Pcon (SOME $ Short «[]») [], NONE,
              App Opapp [Var (Short «k»); Var (Short «t»)]);
            (Pany, NONE,
              Con (SOME $ Short «Ex») [Lit $ StrLit «Arity mismatch»]);
          ])
      ];
  ]
End

Definition scheme_basis_list_def:
  scheme_basis_list = Dletrec NoLocs [
    («allocate_list», «ts», Mat (Var (Short «ts»)) [
      (Pcon (SOME $ Short «[]») [], NONE,
        Con (SOME $ Short «Null») []);
      (Pcon (SOME $ Short «::») [Pvar «t»; Pvar «ts'»], NONE,
        Con (SOME $ Short «PairP») [
          App AallocFixed [
            Var (Short «t»);
            App Opapp [Var (Short «allocate_list»); Var (Short «ts'»)]
          ]
        ])
    ])
  ]
End

Definition scheme_basis_app_def:
  scheme_basis_app = Dletrec NoLocs [
    («callcc», «k», Fun «ts» $ Mat (Var (Short «ts»)) [
      (Pcon (SOME $ Short «[]») [], NONE,
        Con (SOME $ Short «Ex») [Lit $ StrLit «Arity mismatch»]);
      (Pcon (SOME $ Short «::») [Pvar «t»; Pvar «ts»], NONE,
        Mat (Var (Short «ts»)) [
          (Pcon (SOME $ Short «[]») [], NONE,
            Let (SOME «k'») (
              Fun «t0» $ App Opapp [
                App Opapp [
                  App Opapp [Var (Short «app»);Var (Short «k»)];
                  Var (Short «t»)];
                cons_list [Var (Short «t0»)]]
            ) $ App Opapp [Var (Short «k'»); Con (SOME $ Short «Throw») [Var (Short «k»)]]);
          (Pany, NONE,
            Con (SOME $ Short «Ex») [Lit $ StrLit «Arity mismatch»])
        ])
    ]);
    («app», «k», Fun «fn» $ Mat (Var (Short «fn»)) [
      (Pcon (SOME $ Short «Prim») [Pcon (SOME $ Short «SAdd») []], NONE,
        App Opapp [App Opapp [Var (Short «sadd»); Var (Short «k»)]; Lit $ IntLit 0]);
      (Pcon (SOME $ Short «Prim») [Pcon (SOME $ Short «SMul») []], NONE,
        App Opapp [App Opapp [Var (Short «smul»); Var (Short «k»)]; Lit $ IntLit 1]);
      (Pcon (SOME $ Short «Prim») [Pcon (SOME $ Short «SMinus») []], NONE,
        App Opapp [Var (Short «sminus»); Var (Short «k»)]);
      (Pcon (SOME $ Short «Prim») [Pcon (SOME $ Short «SEqv») []], NONE,
        App Opapp [Var (Short «seqv»); Var (Short «k»)]);
      (Pcon (SOME $ Short «Prim») [Pcon (SOME $ Short «Cons») []], NONE,
        App Opapp [Var (Short «cons»); Var (Short «k»)]);
      (Pcon (SOME $ Short «Prim») [Pcon (SOME $ Short «Car») []], NONE,
        App Opapp [Var (Short «car»); Var (Short «k»)]);
      (Pcon (SOME $ Short «Prim») [Pcon (SOME $ Short «Cdr») []], NONE,
        App Opapp [Var (Short «cdr»); Var (Short «k»)]);
      (Pcon (SOME $ Short «Prim») [Pcon (SOME $ Short «IsNull») []], NONE,
        App Opapp [Var (Short «isnull»); Var (Short «k»)]);
      (Pcon (SOME $ Short «Prim») [Pcon (SOME $ Short «IsPair») []], NONE,
        App Opapp [Var (Short «ispair»); Var (Short «k»)]);
      (Pcon (SOME $ Short «Prim») [Pcon (SOME $ Short «CallCC») []], NONE,
        App Opapp [Var (Short «callcc»); Var (Short «k»)]);
      (Pcon (SOME $ Short «Proc») [Pvar «e»], NONE,
        App Opapp [Var (Short «e»); Var (Short «k»)]);
      (Pcon (SOME $ Short «Throw») [Pvar «k'»], NONE,
        App Opapp [Var (Short «throw»); Var (Short «k'»)]);
      (Pany, NONE, Fun «_» $ Con (SOME $ Short «Ex») [Lit $ StrLit«Not a procedure»])
    ])
  ]
End

Definition static_scope_check_def:
  static_scope_check p = if static_scope ∅ p
    then INR p
    else INL «Not statically scoped or duplicate parameter in lambda or letrec»
End

Definition codegen_def:
  codegen p = INR $ scheme_basis_types ++ scheme_basis ++ [scheme_basis_list; scheme_basis_app] ++ [
    Dlet NoLocs (Pvar «res») $ compile_scheme_prog p;
    Dlet NoLocs Pany $ Mat (Var (Short «res»)) [
      (Pcon (SOME $ Short «SNum») [Pvar «n»], NONE,
        App (FFI «scheme_out») [Lit $ StrLit «num»; App Aw8alloc [Lit $ IntLit 0; Lit $ Word8 0w]]);
      (Pcon (SOME $ Short «SBool») [Pcon (SOME $ Short «True») []], NONE,
        App (FFI «scheme_out») [Lit $ StrLit «#t»; App Aw8alloc [Lit $ IntLit 0; Lit $ Word8 0w]]);
      (Pcon (SOME $ Short «SBool») [Pcon (SOME $ Short «False») []], NONE,
        App (FFI «scheme_out») [Lit $ StrLit «#f»; App Aw8alloc [Lit $ IntLit 0; Lit $ Word8 0w]]);
      (Pcon (SOME $ Short «Ex») [Pvar «ex»], NONE,
        App (FFI «scheme_out») [Var (Short «ex»); App Aw8alloc [Lit $ IntLit 0; Lit $ Word8 0w]]);
      (Pcon (SOME $ Short «Wrong») [Pany], NONE,
        App (FFI «scheme_out») [Lit $ StrLit «unspecified»; App Aw8alloc [Lit $ IntLit 0; Lit $ Word8 0w]]);
      (Pcon (SOME $ Short «PairP») [Pany], NONE,
        App (FFI «scheme_out») [Lit $ StrLit «pair»; App Aw8alloc [Lit $ IntLit 0; Lit $ Word8 0w]]);
      (Pcon (SOME $ Short «Null») [], NONE,
        App (FFI «scheme_out») [Lit $ StrLit «null»; App Aw8alloc [Lit $ IntLit 0; Lit $ Word8 0w]]);
      (Pany, NONE,
        App (FFI «scheme_out») [Lit $ StrLit «proc»; App Aw8alloc [Lit $ IntLit 0; Lit $ Word8 0w]]);
    ]
  ]
End

(*
open scheme_parsingTheory;
open scheme_to_cakeTheory;
EVAL “cps_transform $ OUTR $ parse_to_ast
«(cons 1 2)»”
*)
