{
  description = "Lean 4 signals library";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";
    flake-parts.url = "github:hercules-ci/flake-parts";
    lean4-nix = {
      url = "github:lenianiva/lean4-nix";
      inputs.nixpkgs.follows = "nixpkgs";
    };
  };

  outputs = inputs @ {
    nixpkgs,
    flake-parts,
    lean4-nix,
    ...
  }:
    flake-parts.lib.mkFlake {inherit inputs;} {
      systems = [
        "aarch64-darwin"
        "aarch64-linux"
        "x86_64-darwin"
        "x86_64-linux"
      ];

      perSystem = {
        system,
        pkgs,
        ...
      }: let
        lake2nix = pkgs.callPackage lean4-nix.lake {};
      in {
        _module.args.pkgs = import nixpkgs {
          inherit system;
          overlays = [(lean4-nix.readToolchainFile ./lean-toolchain)];
          config.allowUnfree = true;
        };

        packages.default = lake2nix.mkPackage {
          name = "leansignals";
          src = ./.;
          installArtifacts = false;
          depOverride = {
            proofwidgets = {
              # ProofWidgets JS assets are prebuilt in the pinned source (widget/js).
              # Disable the JS build need so Nix doesn't invoke npm in a read-only store.
              preBuild = ''
                chmod -R u+w widget .lake lakefile.lean 2>/dev/null || true
                substituteInPlace lakefile.lean \
                  --replace-fail "needs := #[widgetJsAll]" "needs := #[]" || true
              '';
              buildPhase = ''
                runHook preBuild
                lake build ProofWidgets
                lake build ProofWidgets:shared
                lake build ProofWidgets:static
                runHook postBuild
              '';
            };
          };
          postInstall = ''
            install -Dm755 .lake/build/bin/leansignals $out/bin/leansignals
          '';
        };

        devShells.default = pkgs.mkShell {
          packages = with pkgs; [
            lean.lean-all
            elan
            git
            curl
            deadnix
            nixd
            statix
            treefmt
            (vscode-with-extensions.override {
              vscodeExtensions = with pkgs.vscode-extensions; [
                tamasfe.even-better-toml
                leanprover.lean4
                jnoortheen.nix-ide
              ];
            })
            zulip
          ];
        };
      };
    };
}

